// Independent three-edge test: pair marked boundary points in the original
// complementary polygons, and use four darts per crossing for terminal faces.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::vector<int>;
using Rows=std::vector<Word>;
using Bits=std::uint64_t;

struct Faces {
    Word vertical;
    std::vector<unsigned char> seen;
    bool fills(const Word &w,int genus) {
        const int n=int(w.size());
        if (!n) return false;
        vertical.resize(n); seen.assign(4*n,0);
        for (int j=0;j<n;++j) vertical[std::abs(w[j])-1]=j;
        int f=0; bool bigon=false;
        for (int start=0;start<4*n;++start) if (!seen[start]) {
            int dart=start, length=0; ++f;
            do {
                seen[dart]=1; ++length;
                int v=dart/4, d=dart%4;
                if (d==0) v=v+1==n?0:v+1;
                else if (d==2) v=v==0?n-1:v-1;
                else {
                    int j=vertical[v];
                    j=d==1?(j+1==n?0:j+1):(j==0?n-1:j-1);
                    v=std::abs(w[j])-1;
                }
                const int turn=w[vertical[v]]>0?1:3;
                dart=4*v+(d+2+turn)%4;
            } while (dart!=start);
            if (length==2) bigon=true;
        }
        if (f<n+2-2*genus) throw std::runtime_error("ambient genus too small");
        if (f==n+2-2*genus && bigon) throw std::runtime_error("filling word has a bigon");
        return f==n+2-2*genus;
    }
};

struct Polygons {
    Rows polygons, strips;
    Word mate;
    Polygons(const Word &w) {
        const int n=int(w.size());
        Word across(2*n), sign(2*n), next(2*n), parallel(2*n,-1), seen(2*n), label(2*n,-1), port;
        for (int j=0;j<n;++j) {
            int a=w[j],b=w[(j+1)%n];
            int p=2*(std::abs(a)-1)+(a<0), q=2*(std::abs(b)-1)+(b>0);
            across[p]=q; across[q]=p; sign[p]=j+1; sign[q]=-j-1;
        }
        for (int p=0;p<2*n;++p) {
            int q=across[p]; next[p]=(q%2 ? q+2*n-2 : q+2)%(2*n);
        }
        for (int p=0;p<2*n;++p) if (!seen[p]) {
            Word poly; int q=p;
            do {seen[q]=1;poly.push_back(q);q=next[q];} while(q!=p);
            if (poly.size()==2) {parallel[p]=poly[1];parallel[poly[1]]=p;continue;}
            if (poly.size()<3) throw std::runtime_error("bigon in cut surface");
            polygons.emplace_back();
            for (int u:poly) {label[u]=int(port.size());polygons.back().push_back(label[u]);port.push_back(u);}
        }
        for (int p:port) {
            strips.emplace_back(); int q=p;
            for (;;) {
                strips.back().push_back(sign[q]); q=across[q];
                if (parallel[q]<0) break;
                q=parallel[q];
            }
            mate.push_back(label[q]);
        }
    }
    Word key() const {
        Word k=mate; k.push_back(-1);
        for (const auto &p:polygons) k.push_back(int(p.size()));
        return k;
    }
};

// A noncrossing pairing of cyclically ordered points is determined by the
// partner of the first point and independent pairings on the two intervals.
Rows matchings(const Word &p) {
    if(p.empty())return {{}};
    Rows result;
    for(unsigned j=1;j<p.size();j+=2) {
        auto left=matchings(Word(p.begin()+1,p.begin()+j));
        auto right=matchings(Word(p.begin()+j+1,p.end()));
        for(const auto &a:left) for(const auto &b:right) {
            Word pairs{p[0],p[j]};pairs.insert(pairs.end(),a.begin(),a.end());
            pairs.insert(pairs.end(),b.begin(),b.end());result.push_back(std::move(pairs));
        }
    }
    return result;
}

Rows make_routes(const Polygons &p) {
    Word edge(p.mate.size()); int e=0;
    for(unsigned d=0;d<p.mate.size();++d) if (int(d)<p.mate[d]) edge[d]=edge[p.mate[d]]=e++;
    if(e>=63)throw std::runtime_error("this compact polygon checker supports at most 62 bands");
    std::vector<Bits> pivots(e,0);
    for(const auto &poly:p.polygons) {
        Bits row=0;
        for(int d:poly) row^=Bits(1)<<edge[d];
        for(int j=e-1;j>=0 && row;--j) if((row>>j)&1) {
            if(pivots[j])row^=pivots[j];else{pivots[j]=row;break;}
        }
    }
    std::vector<Bits> vectors{0};
    for(int j=0;j<e;++j) if(!pivots[j]){
        Bits solution=Bits(1)<<j;
        for(int k=0;k<e;++k) if(pivots[k]){
            Bits inter=pivots[k]&solution;bool odd=false;
            while(inter){odd=!odd;inter&=inter-1;}
            if(odd)solution|=Bits(1)<<k;
        }
        size_t size=vectors.size();
        for(size_t i=0;i<size;++i)vectors.push_back(vectors[i]^solution);
    }
    Rows result; Word join(p.mate.size());
    for(Bits mask:vectors) if(mask) {
        std::vector<Rows> choices; int first=-1,marks=0;
        for(const auto &poly:p.polygons){
            Word active;
            for(int d:poly)if((mask>>edge[d])&1){active.push_back(d);if(first<0)first=d;++marks;}
            if(active.size()%2)throw std::runtime_error("parity calculation failed");
            choices.push_back(matchings(active));
        }
        std::function<void(unsigned)> choose=[&](unsigned i){
            if(i==choices.size()){
                Word r;int d=first;
                do {r.push_back(d);d=join[p.mate[d]];}while(d!=first);
                if(2*int(r.size())==marks)result.push_back(std::move(r));
                return;
            }
            for(const auto &pairs:choices[i]){
                for(unsigned j=0;j<pairs.size();j+=2){join[pairs[j]]=pairs[j+1];join[pairs[j+1]]=pairs[j];}
                choose(i+1);
            }
        };
        choose(0);
    }
    return result;
}

int main(int argc,char **argv) {
    try {
        if(argc!=2)throw std::runtime_error("usage: polygon_three GENUS < first-neighbor-words.txt");
        int g=std::stoi(argv[1]);if(g<2)throw std::runtime_error("genus must be at least two");
        std::map<Word,Rows> cache; Faces faces; std::uint64_t count=0,terminal=0;
        for(std::string line;std::getline(std::cin,line);){
            std::istringstream input(line);Word w;
            for(int a;input>>a;)w.push_back(a);
            if(!input.eof())throw std::runtime_error("expected signed integers");
            Word by_arc(w.size()),child;
            for(int a:w)if(!a || a < -int(w.size()) || a>int(w.size()) || by_arc[std::abs(a)-1]++)
                throw std::runtime_error("expected a signed permutation");
            if(!faces.fills(w,g)) {std::cout<<"shortcut at first move "<<count<<std::endl;return 2;}
            Polygons p(w);
            auto [entry,fresh]=cache.try_emplace(p.key());
            if(fresh)entry->second=make_routes(p);
            for(const auto &r:entry->second){
                std::fill(by_arc.begin(),by_arc.end(),0);int label=0;
                for(int d:r)for(int a:p.strips[d])by_arc[std::abs(a)-1]=(a>0?1:-1)*(++label);
                child.clear();for(int a:by_arc)if(a)child.push_back(a);
                ++terminal;
                if(!faces.fills(child,g)){std::cout<<"shortcut at first move "<<count<<std::endl;return 2;}
            }
            ++count;
        }
        std::cout<<"first_moves "<<count<<" filling_terminals "<<terminal<<std::endl;
    } catch(const std::exception &e){std::cerr<<e.what()<<std::endl;return 1;}
}
