// Exhaust the BMM first-neighbor lists for one filling genus-two diagram.
// Build with c++ -O3 -std=c++17 -pthread branch_audit.cpp -o branch_audit.
#define CURVE_DISCOVERY_LIBRARY
#include "discovery.cpp"
#include <atomic>
#include <mutex>
#include <thread>

namespace {
struct CacheShard {
    mutex lock;
    unordered_map<string, int> exclusions;
};
array<CacheShard, 64> cache;

// An arc of the second curve matches one endpoint on a side of the first
// curve to another. On each recorded interval the matching has slope +1
// between opposite sides and -1 on the same side. Its length and the first
// image on each side determine both matching functions on that interval.
string matchingKey(const Word &word, Word &mate, Word &breaks) {
    const int n = static_cast<int>(word.size());
    if (n < 3) return {};
    mate.resize(2*n);
    int previous = word.back();
    for (int value : word) {
        int from = (previous < 0 ? n : 0) + abs(previous)-1;
        int to = (value > 0 ? n : 0) + abs(value)-1;
        mate[from] = to;
        mate[to] = from;
        previous = value;
    }
    auto wrap = [n](int j) { return j < 0 ? j+n : (j >= n ? j-n : j); };
    breaks.clear();
    for (int j=0; j<n; ++j) {
        int before = j == 0 ? n-1 : j-1;
        for (int side : {0,1}) {
            int a = mate[side*n+before], b = mate[side*n+j];
            int other = (a>=n);
            int slope = other == side ? -1 : 1;
            if ((b>=n) != other || b-other*n != wrap(a-other*n+slope)) {
                breaks.push_back(j);
                break;
            }
        }
    }
    if (breaks.empty()) breaks.push_back(0);
    if (breaks.size() > 32) return {};  // Uncompressed fallback.
    int blocks = static_cast<int>(breaks.size());
    auto length = [&](int i) {
        int delta = breaks[(i+1)%blocks]-breaks[i];
        return delta <= 0 ? delta+n : delta;
    };
    int start = 0;
    for (int i=1; i<blocks; ++i)
        if (length(i) > length(start)) start = i;
    string best;
    for (int direction : {1,-1}) for (int exchange : {0,1}) {
        int origin = wrap(breaks[start] + (direction<0 ? length(start)-1 : 0));
        vector<int> data{n};
        for (int step=0; step<blocks; ++step) {
            int i = (start+direction*step+blocks)%blocks;
            int width = length(i);
            int j = wrap(breaks[i] + (direction<0 ? width-1 : 0));
            data.push_back(width);
            for (int side : {0,1}) {
                int endpoint = mate[(side^exchange)*n+j];
                int sideOfImage=(endpoint>=n);
                data.push_back((sideOfImage^exchange)*n + wrap(direction*(endpoint-sideOfImage*n-origin)));
            }
        }
        string key(reinterpret_cast<const char*>(data.data()),data.size()*sizeof(int));
        if (best.empty() || key<best) best=std::move(key);
    }
    return best;
}

// A bigon face needs consecutive labels with opposite crossing signs. If
// there is no bigon, a genus-one capped ribbon must have the crossing order
// of two primitive straight torus curves. Otherwise a pair on S_2 fills.
bool certifiesFilling(const Word &word) {
    const int n=static_cast<int>(word.size());
    if (n<4) return false;
    const int torusStep = (abs(word[1])-abs(word[0])+n)%n;
    bool torusOrder=true;
    int last=word.back();
    for (int value : word) {
        int step=abs(value)-abs(last);
        if ((last>0)!=(value>0) && (abs(step)==1 || abs(step)==n-1)) return false;
        if (step<0) step+=n;
        if (step!=torusStep || (value>0)!=(word[0]>0)) torusOrder=false;
        last=value;
    }
    return !torusOrder;
}

void makeChild(const Chart &chart, const Route &route, int n, Word &child, Word &slots) {
    int stride=1;
    for (Hit h : route.hits) stride=max(stride,1+max(h.pos,h.rev));
    slots.assign(size_t(n)*stride,0);
    int label=0;
    for (Hit h : route.hits) for (int dart : chart.strips[h.side]) {
        ++label;
        int position=(dart/2)*stride+((dart&1) ? h.rev : h.pos);
        slots[position]=(dart&1) ? -label : label;
    }
    child.clear();
    for (int value : slots) if (value!=0) child.push_back(value);
    if (static_cast<int>(child.size())!=label) throw runtime_error("duplicate normal crossing");
}

int routeBound(const Chart &chart, int budget) {
    int bound=budget-(chart.fullSupport() ? 2 : 1);
    if (bound<1 || bound>5) throw runtime_error("generate an atlas supporting this reference-arc bound");
    return bound;
}

struct Search {
    Engine ribbon;
    array<Scratch,8> work;
    array<Word,8> slots;
    Word matching, breaks;
    bool reference;
    explicit Search(bool useReference) : reference(useReference) {}

    bool within(const Word &word, int budget) {
        if (budget==2) {
            if (!reference && certifiesFilling(word)) return false;
            return !ribbon.ribbonFills(word);
        }
        string key;
        CacheShard *shard=nullptr;
        if (!reference) {
            key=matchingKey(word,matching,breaks);
            if (!key.empty()) {
                shard=&cache[hash<string>{}(key)%cache.size()];
                lock_guard<mutex> guard(shard->lock);
                auto it=shard->exclusions.find(key);
                if (it!=shard->exclusions.end() && it->second>=budget) return false;
            }
        }
        Scratch &s=work[budget];
        int status=cut(word,s);
        if (status<0) throw runtime_error("nonminimal filling input");
        if (status==0) return true;
        const auto &routes=shapes[s.chart.shape].routes[routeBound(s.chart,budget)];
        for (const Route &route : routes) {
            if (reference) neighbor(s.chart,route,s.child,s.points);
            else makeChild(s.chart,route,static_cast<int>(word.size()),s.child,slots[budget]);
            if (within(s.child,budget-1)) return true;
        }
        if (shard) {
            lock_guard<mutex> guard(shard->lock);
            if (shard->exclusions.size()>30000) shard->exclusions.clear();
            int &excluded=shard->exclusions[std::move(key)];
            excluded=max(excluded,budget);
        }
        return false;
    }
};

Word readWord(const string &path) {
    ifstream input(path);
    if (!input) throw runtime_error("cannot open signed-word file");
    Word word;
    int value;
    while (input>>value) word.push_back(value);
    if (!input.eof() || word.empty()) throw runtime_error("invalid signed word");
    vector<bool> present(word.size()+1,false);
    for (int v : word) {
        long long label=abs(static_cast<long long>(v));
        if (label==0 || label>(long long)word.size() || present[label])
            throw runtime_error("input is not a signed permutation");
        present[label]=true;
    }
    return word;
}

// This second, uncompressed key is used only at the root. The signed cyclic
// differences reconstruct all crossing labels once a first label is chosen.
// A least cyclic rotation can be found in linear time by skipping the losing
// prefix up to and including the first mismatch.
int leastRotation(const Word &data) {
    int n=static_cast<int>(data.size()), i=0, j=1, matched=0;
    while (i<n && j<n && matched<n) {
        int a=data[(i+matched)%n], b=data[(j+matched)%n];
        if (a==b) { ++matched; continue; }
        if (a>b) {
            i+=matched+1;
            if (i==j) ++i;
        } else {
            j+=matched+1;
            if (j==i) ++j;
        }
        matched=0;
    }
    return min(i,j);
}

string orderedDiagramKey(const Word &word) {
    int n=static_cast<int>(word.size());
    Word best, data(n);
    for (int traversal : {1,-1}) for (int direction : {1,-1}) for (int sign : {1,-1}) {
        int at=0;
        for (int j=0; j<n; ++j) {
            int next=(at+traversal+n)%n;
            int difference=direction*(abs(word[next])-abs(word[at]));
            if (difference<0) difference+=n;
            data[j]=2*difference+(sign*word[at]>0);
            at=next;
        }
        int start=leastRotation(data);
        rotate(data.begin(),data.begin()+start,data.end());
        if (best.empty() || data<best) best=data;
    }
    return string(reinterpret_cast<const char*>(best.data()),best.size()*sizeof(int));
}

struct RootCase {
    Word child;
    vector<int> indices;
};

int audit(int argc, char **argv) {
    if (argc<4 || argc>8)
        throw runtime_error("usage: branch_audit ATLAS WORD BUDGET [JOBS [FIRST END [reference]]]");
    atlas(argv[1]);
    Word word=readWord(argv[2]);
    int budget=stoi(argv[3]);
    if (budget<3 || budget>7) throw runtime_error("supported budgets are 3 through 7");
    Scratch root;
    if (cut(word,root)!=1) throw runtime_error("expected a filling pair in minimal position");
    const auto &routes=shapes[root.chart.shape].routes[routeBound(root.chart,budget)];
    vector<pair<int,int>> order;
    for (int i=0; i<(int)routes.size(); ++i)
        order.emplace_back(windingCost(root.chart.w,routes[i]),i);
    sort(order.begin(),order.end());
    if (argc==5 && string(argv[4])=="words") {
        Word child;
        vector<pair<int,int>> points;
        for (int j=0; j<(int)order.size(); ++j) {
            neighbor(root.chart,routes[order[j].second],child,points);
            cout<<j<<" "<<child.size();
            for (int value : child) cout<<" "<<value;
            cout<<'\n';
        }
        return 0;
    }
    int first=argc>5 ? stoi(argv[5]) : 0;
    int end=argc>6 ? stoi(argv[6]) : static_cast<int>(order.size());
    int jobs=argc>4 ? stoi(argv[4]) : 1;
    bool reference=argc==8;
    if (reference && string(argv[7])!="reference") throw runtime_error("unknown search mode");
    if (jobs<1 || first<0 || first>=end || end>(int)order.size()) throw runtime_error("invalid range");
    cout<<"root "<<budget<<" routes "<<order.size()<<" range "<<first<<" "<<end<<endl;
    vector<RootCase> cases;
    unordered_map<string,int> representatives;
    vector<pair<int,int>> points;
    for (int j=first; j<end; ++j) {
        Word child;
        neighbor(root.chart,routes[order[j].second],child,points);
        if (!reference && !child.empty()) {
            string key=orderedDiagramKey(child);
            auto result=representatives.emplace(std::move(key),static_cast<int>(cases.size()));
            if (!result.second) {
                cases[result.first->second].indices.push_back(j);
                continue;
            }
        }
        cases.push_back({std::move(child),{j}});
    }
    cout<<"root classes "<<cases.size()<<endl;
    mutex output;
    atomic<int> next{0};
    atomic<bool> found{false}, failed{false};
    auto worker=[&] {
        try {
            Search search(reference);
            while (!found && !failed) {
                int j=next++;
                if (j>=static_cast<int>(cases.size())) break;
                const auto &current=cases[j];
                bool shortPath=search.within(current.child,budget-1);
                if (shortPath) found=true;
                lock_guard<mutex> guard(output);
                for (int index : current.indices)
                    cout<<"branch "<<index<<" child "<<current.child.size()<<" within "
                        <<shortPath<<" representative "<<current.indices.front()<<'\n';
                cout.flush();
            }
        } catch (const exception &error) {
            failed=true;
            lock_guard<mutex> guard(output);
            cerr<<error.what()<<endl;
        }
    };
    vector<thread> workers;
    for (int j=0; j<min(jobs,end-first); ++j) workers.emplace_back(worker);
    for (thread &t : workers) t.join();
    if (failed) return 1;
    cout<<(first==0 && end==(int)order.size() ? "within " : "range-within ")
        <<budget<<" "<<found<<endl;
    return 0;
}
}

int main(int argc,char **argv) {
    try {
        return audit(argc,argv);
    } catch (const exception &error) {
        cerr<<error.what()<<endl;
        return 1;
    }
}
