// Decide a bounded distance for a minimal signed curve pair on closed S_g.
// Each input line is one signed word. Build with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::vector<int>;
using Triple = std::array<int,3>;
using Route = std::vector<Triple>;

struct Triangulation {
    Word opposite, original_sides;
    std::vector<Word> bands;
    bool full = true;
};

struct Workspace {
    Word pos, neg, next, joined, sides, position, polygon, diagonal_span, child, by_arc;
    std::vector<unsigned char> seen;
    std::vector<Triple> hits;
    Triangulation triangulation;

    bool filling(const Word &word, int genus, bool build) {
        const int n = int(word.size());
        if (!n) return false;
        pos.resize(n); neg.resize(n); next.resize(2*n);
        for (int j=0;j<n;++j) {
            int outgoing=2*j, incoming=j==0 ? 2*n-1 : 2*j-1;
            if (word[j]<0) std::swap(outgoing,incoming);
            pos[std::abs(word[j])-1]=outgoing;
            neg[std::abs(word[j])-1]=incoming;
        }
        for (int j=0;j<n;++j) {
            next[pos[j]^1]=pos[(j+1)%n];
            next[neg[j]^1]=neg[(j+n-1)%n];
        }
        seen.assign(2*n,0);
        if (build) { joined.assign(2*n,-1); sides.clear(); diagonal_span.clear(); }
        int faces=0, fresh=2*n;
        bool bigon=false;
        for (int p=0;p<2*n;++p) if (!seen[p]) {
            ++faces;
            if (next[p]==p) {seen[p]=1;bigon=true;continue;}
            int q=p;
            if (build) polygon.clear();
            do {
                seen[q]=1;
                if (build) polygon.push_back(q);
                q=next[q];
            } while (q!=p);
            if (!build) continue;
            if (polygon.size()==2) {
                joined[p]=polygon[1]; joined[polygon[1]]=p;
                continue;
            }
            int first=p;
            for (unsigned j=1;j+2<polygon.size();++j) {
                sides.insert(sides.end(),{first,polygon[j],fresh});
                int span=std::min(int(j)+1,int(polygon.size()-j-1));
                diagonal_span.insert(diagonal_span.end(),{span,span});
                first=fresh+1; fresh+=2;
            }
            sides.insert(sides.end(),{first,polygon[polygon.size()-2],polygon.back()});
        }
        if (faces<n+2-2*genus) throw std::runtime_error("crossing word exceeds the supplied genus");
        if (faces!=n+2-2*genus) return false;
        if (bigon) throw std::runtime_error("a disk bigon needs simplification");
        if (!build) return true;
        if (int(sides.size())!=12*genus-12) throw std::runtime_error("wrong triangle count");
        auto &tr=triangulation;
        position.resize(fresh); tr.opposite.resize(sides.size()); tr.bands.resize(sides.size());
        tr.original_sides.resize(sides.size());
        tr.full=true;
        for (unsigned i=0;i<sides.size();++i) position[sides[i]]=int(i);
        for (unsigned i=0;i<sides.size();++i) {
            int d=sides[i], other=d^1;
            auto &strip=tr.bands[i]; strip.clear();
            tr.original_sides[i]=d>=2*n ? diagonal_span[d-2*n] : 1;
            if (d>=2*n) tr.full=false;
            else for (;;) {
                strip.push_back(d); other=d^1;
                if (joined[other]<0) break;
                d=joined[other];
            }
            tr.opposite[i]=position[other];
        }
        return true;
    }

    const Word &neighbor(const Route &route) {
        hits.clear();
        for (auto [side,t,reverse]:route) for (int dart:triangulation.bands[side]) {
            int number=int(hits.size())+1;
            hits.push_back({dart/2,(dart&1)?reverse:t,(dart&1)?-number:number});
        }
        std::sort(hits.begin(),hits.end());
        child.clear();
        for (auto hit:hits) child.push_back(hit[2]);
        return child;
    }

    // At the last move the band bound is one. Each actual arc can
    // therefore contribute at most one hit, already ordered by its index.
    const Word &single_neighbor(const Route &route,std::size_t n) {
        by_arc.assign(n,0);
        int label=0;
        for (const auto &step:route) for (int dart:triangulation.bands[step[0]]) {
            if (by_arc[dart/2]) throw std::runtime_error("original arc used twice at budget three");
            ++label;
            by_arc[dart/2]=dart%2 ? -label : label;
        }
        child.clear();
        for (int a:by_arc) if (a) child.push_back(a);
        return child;
    }
};

std::vector<Route> normal_routes(const Word &opp,const Word &limits) {
    int k=int(opp.size()/2);
    Word edge(2*k),weights(k),width(2*k);
    int next=0;
    Word bound(k);
    for (int d=0;d<2*k;++d) if (d<opp[d]) {
        bound[next]=limits[d];
        edge[d]=edge[opp[d]]=next++;
    }
    std::vector<std::vector<Triple>> completed(k);
    for (int d=0;d<2*k;d+=3) {
        Triple tri{edge[d],edge[d+1],edge[d+2]};
        completed[*std::max_element(tri.begin(),tri.end())].push_back(tri);
    }
    std::vector<Route> result;
    std::function<void(int)> enumerate=[&](int i) {
        if (i<k) {
            for (int a=0;a<=bound[i];++a) {
                weights[i]=a;
                bool valid=true;
                for (auto [u,v,w]:completed[i]) {
                    int x=weights[u],y=weights[v],z=weights[w];
                    if ((x+y+z)%2 || x+y<z || x+z<y || y+z<x) {valid=false;break;}
                }
                if (valid) enumerate(i+1);
            }
            return;
        }
        int total=std::accumulate(weights.begin(),weights.end(),0);
        if (!total) return;
        for (int d=0;d<2*k;++d) width[d]=weights[edge[d]];
        int start=-1;
        for (int p=0;p<2*k && start<0;p+=3) for (int u=0;u<3;++u) {
            if (width[p+u]+width[p+(u+1)%3]>width[p+(u+2)%3]) {start=p+u;break;}
        }
        int d=start,t=width[start]-1;
        Route route;
        do {
            int reverse=width[d]-1-t;
            route.push_back({d,t,reverse});
            int p=opp[d], base=3*(p/3);
            int prev=base+(p%3+2)%3, after=base+(p%3+1)%3;
            int left=(width[p]+width[prev]-width[after])/2;
            if (reverse<left) {d=prev;t=width[prev]-1-reverse;}
            else {d=after;t=width[p]-1-reverse;}
        } while (d!=start || t!=width[start]-1);
        if (int(route.size())==total) result.push_back(std::move(route));
    };
    enumerate(0);
    std::stable_sort(result.begin(),result.end(),[](const Route &a,const Route &b){return a.size()<b.size();});
    return result;
}

struct Search {
    int genus;
    bool use_bands;
    std::vector<Workspace> work;
    std::vector<std::uint64_t> calls;
    std::map<std::pair<Word,Word>,std::vector<Route>> cache;
    Search(int g,int budget,bool bands):genus(g),use_bands(bands),work(budget+1),calls(budget+1) {}
    bool within(const Word &word,int budget) {
        ++calls[budget];
        auto &s=work[budget];
        if (!s.filling(word,genus,budget>2)) return true;
        if (budget==2) return false;
        auto &tr=s.triangulation;
        Word limits(tr.opposite.size(),budget-(tr.full?2:1));
        if (use_bands) for (unsigned i=0;i<limits.size();++i)
            limits[i]=(budget-2)*tr.original_sides[i];
        auto [it,inserted]=cache.try_emplace({tr.opposite,limits});
        if (inserted) it->second=normal_routes(tr.opposite,limits);
        for (const auto &route:it->second) {
            const auto &child=(use_bands && budget==3)
                ? s.single_neighbor(route,word.size()) : s.neighbor(route);
            if (within(child,budget-1)) return true;
        }
        return false;
    }
};

int main(int argc,char **argv) {
    try {
        if (argc<3 || argc>4 || (argc==4 && std::string(argv[3])!="bands"))
            throw std::runtime_error("usage: surface_distance GENUS EDGE_BUDGET [bands] < signed-words.txt");
        int genus=std::stoi(argv[1]),budget=std::stoi(argv[2]);
        if (genus<2 || budget<2) throw std::runtime_error("genus and edge budget must be at least two");
        Search search(genus,budget,argc==4);
        for (std::string line;std::getline(std::cin,line);) {
            std::istringstream input(line); Word word;
            for (int a;input>>a;) word.push_back(a);
            if (!input.eof()) throw std::runtime_error("expected space-separated integers");
            Word labels(word.size());
            for (int a:word) {
                if (!a || a < -int(word.size()) || a > int(word.size()) || labels[std::abs(a)-1]++)
                    throw std::runtime_error("expected a signed permutation");
            }
            std::fill(search.calls.begin(),search.calls.end(),0);
            bool answer=search.within(word,budget);
            std::cout<<"crossings "<<word.size()<<" within "<<budget<<" "<<answer<<" calls";
            for (int b=budget;b>=2;--b) std::cout<<" "<<search.calls[b];
            std::cout<<std::endl;
        }
    } catch(const std::exception &e){std::cerr<<e.what()<<std::endl;return 1;}
}
