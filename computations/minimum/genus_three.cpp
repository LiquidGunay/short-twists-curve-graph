// Positive band systems on the complement of a nonseparating curve.
// Build with c++ -O3 -std=c++17 genus_three.cpp -o genus_three.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::vector<int>;
using Rows = std::vector<Row>;
using Count = std::uint64_t;
#include "width_constraints.hpp"
#include "coordinate_intervals.hpp"

struct Map {
    Row turn, mate, vertex, edge;
    int vertices = 0, edges = 0;

    void add_vertex(int degree) {
        int begin = int(turn.size());
        for (int j=0;j<degree;++j) {
            turn.push_back(begin+(j+1)%degree);
            mate.push_back(-1);
            vertex.push_back(vertices);
        }
        ++vertices;
    }
    void remove_vertex(int begin) {
        --vertices;
        turn.resize(begin); mate.resize(begin); vertex.resize(begin);
    }
    void index_edges() {
        edges=0; edge.resize(mate.size());
        for (int p=0;p<int(mate.size());++p) if (p<mate[p]) {
            edge[p]=edge[mate[p]]=edges++;
        }
    }
    Rows boundaries() const {
        Row seen(mate.size()); Rows answer;
        for (int p=0;p<int(mate.size());++p) if (!seen[p]) {
            Row cycle; int q=p;
            do { seen[q]=1; cycle.push_back(q); q=turn[mate[q]]; } while(q!=p);
            answer.push_back(cycle);
        }
        return answer;
    }
    std::string rooted_code(int start) const {
        Row order{start}, index(mate.size(),-1);
        index[start]=0;
        std::string code;
        for (unsigned i=0;i<order.size();++i) {
            for (int next:{turn[order[i]],mate[order[i]]}) {
                if (index[next]<0) { index[next]=int(order.size()); order.push_back(next); }
                code.push_back(char(1+index[next]));
            }
        }
        return code;
    }
    Rows circuits() const {
        Rows incident(vertices), result; Row exits;
        for (int p=0;p<int(mate.size());++p) incident[vertex[p]].push_back(p);
        std::set<unsigned> recorded;
        for (int start=0;start<vertices;++start) {
            std::function<void(int,unsigned,unsigned)> search=[&](int v,unsigned visited,unsigned used) {
                for (int p:incident[v]) {
                    unsigned bit=1u<<edge[p]; int next=vertex[mate[p]];
                    if (used&bit || next<start) continue;
                    exits.push_back(p);
                    if (next==start) {
                        if (recorded.insert(used|bit).second) result.push_back(exits);
                    } else if (!(visited&(1u<<next))) {
                        search(next,visited|(1u<<next),used|bit);
                    }
                    exits.pop_back();
                }
            };
            search(start,1u<<start,0);
        }
        return result;
    }
};

// Face permutations on two sides of an oriented first curve. Directions
// identify each original arc of the second curve in its traversal order.
struct Cut {
    int count=0, n=0;
    Row partner, direction, next, parallel;
    Cut(const Row &word) : n(int(word.size())), partner(2*n),direction(2*n),next(2*n),parallel(2*n,-1) {
        if (!n) return;
        for (int j=0;j<n;++j) {
            int a=word[j], b=word[(j+1)%n];
            int x=2*(std::abs(a)-1)+(a<0), y=2*(std::abs(b)-1)+(b>0);
            partner[x]=y; partner[y]=x; direction[x]=j+1; direction[y]=-j-1;
        }
        for (int p=0;p<2*n;++p) {
            int q=partner[p];
            next[p]=(q%2 ? q+2*n-2 : q+2)%(2*n);
        }
        Row seen(2*n);
        for (int p=0;p<2*n;++p) if (!seen[p]) {
            ++count; int q=p;
            do { seen[q]=1; q=next[q]; } while(q!=p);
            if (next[p]!=p && next[next[p]]==p) { parallel[p]=next[p]; parallel[next[p]]=p; }
        }
    }
    bool fills(int genus) const {
        if (!n) return false;
        if (count<n+2-2*genus) throw std::runtime_error("ribbon exceeds the ambient genus");
        return count==n+2-2*genus;
    }
    bool has_light_circuit(int genus,int threshold) const {
        if(!fills(genus)) return true;
        Row polygon(2*n,-1), ports;
        int vertices=0;
        for(int p=0;p<2*n;++p) if(parallel[p]<0 && polygon[p]<0) {
            int q=p;
            do { polygon[q]=vertices; ports.push_back(q); q=next[q]; } while(q!=p);
            ++vertices;
        }
        Rows edge(vertices,Row(vertices,threshold));
        Row used(2*n,0);
        for(int p:ports) if(!used[p]) {
            int q=p, weight=0;
            for(;;) {
                q=partner[q]; ++weight;
                if(parallel[q]<0) break;
                q=parallel[q];
            }
            used[p]=used[q]=1;
            int a=polygon[p], b=polygon[q];
            if(a==b) {if(weight<threshold) return true; continue;}
            if(weight+edge[a][b]<threshold) return true;
            edge[a][b]=edge[b][a]=std::min(edge[a][b],weight);
        }
        // For a cycle through at least three vertices, choose its largest
        // vertex k. The other two neighbors of k must be joined by a path
        // whose intermediate vertices are smaller than k.
        Rows distance=edge;
        for(int k=0;k<vertices;++k) {
            for(int i=0;i<k;++i) for(int j=0;j<i;++j)
                if(edge[k][i]+distance[i][j]+edge[k][j]<threshold) return true;
            for(int i=0;i<vertices;++i) for(int j=0;j<i;++j)
                distance[i][j]=distance[j][i]=std::min(distance[i][j],distance[i][k]+distance[k][j]);
        }
        return false;
    }
    bool within(int genus,int budget,int four_min,bool girth_only=false) const {
        if (!fills(genus)) return true;
        if (budget==2) return false;
        if (budget==3 && n<four_min) return true;
        Map graph; Rows strip; Row number(2*n,-1), ports;
        for (int p=0;p<2*n;++p) if (parallel[p]<0 && number[p]<0) {
            int q=p, first=int(ports.size());
            do { number[q]=int(ports.size()); ports.push_back(q); q=next[q]; } while(q!=p);
            if (int(ports.size())-first<3) throw std::runtime_error("nonminimal root");
            graph.add_vertex(int(ports.size())-first);
        }
        for (int id=0;id<int(ports.size());++id) {
            Row hits; int q=ports[id];
            for (;;) {
                hits.push_back(direction[q]); q=partner[q];
                if (parallel[q]<0) break;
                q=parallel[q];
            }
            graph.mate[id]=number[q]; strip.push_back(hits);
        }
        graph.index_edges();
        for (const Row &cycle:graph.circuits()) {
            if(girth_only) {
                int weight=0;
                for(int p:cycle) weight+=int(strip[p].size());
                if(weight<four_min) return true;
                continue;
            }
            Row by_arc(n), child; int label=0;
            for (int p:cycle) for (int arc:strip[p]) {
                if (by_arc[std::abs(arc)-1]) throw std::runtime_error("arc used twice");
                by_arc[std::abs(arc)-1]=(arc>0 ? 1 : -1)*(++label);
            }
            for(int a:by_arc) if(a) child.push_back(a);
            if (Cut(child).within(genus,budget-1,four_min)) return true;
        }
        return false;
    }
};

struct Totals {
    Count widths=0, shifts=0, connected=0, short_paths=0, survivors=0;
};

struct Census {
    const int genus, first, last, target, previous_min;
    const bool stop, use_domains, girth_only, reference, list_spines;
    Map map;
    std::set<std::string> seen;
    std::vector<Totals> rows;
    Count rooted=0;
    bool finished=false;

    Census(int g,int lo,int hi,int distance,const std::string &mode)
        : genus(g), first(lo), last(hi), target(distance),
          previous_min(distance==6 ? 51 : (distance==5 ? 17 : (g==2?4:2*g-1))),
          stop(mode=="first"),use_domains(distance>=5 || mode=="four-dual"),
          girth_only(mode=="five-girth" || distance==6),reference(mode=="six-reference"),
          list_spines(mode=="six-spines"),rows(hi+1) {}

    void gluings(const Rows &circles,const Row &width,int n) {
        ++rows[n].widths;
        Row first_arc(map.edges); int sum=0;
        for(int i=0;i<map.edges;++i) { first_arc[i]=sum; sum+=width[i]; }
        Rows rim(2);
        for(int side=0;side<2;++side) for(int p:circles[side]) {
            int e=map.edge[p], w=width[e]; bool reverse=p>map.mate[p];
            for(int j=0;j<w;++j)
                rim[side].push_back(2*(first_arc[e]+(reverse?w-1-j:j))+reverse);
        }
        if (int(rim[0].size())!=n || int(rim[1].size())!=n) throw std::runtime_error("boundary imbalance");
        std::reverse(rim[1].begin(),rim[1].end());
        Row glue(2*n), label(2*n);
        for (int s=0;s<n;++s) {
            ++rows[n].shifts;
            for(int j=0;j<n;++j) {
                int a=rim[0][j],b=rim[1][(j+s)%n];
                glue[a]=b; glue[b]=a; label[a]=j+1; label[b]=-j-1;
            }
            Row word; int p=rim[0][0];
            do { word.push_back(label[p]); p=glue[p^1]; } while(p!=rim[0][0]);
            if(int(word.size())!=n) continue;
            ++rows[n].connected;
            Row inverse(n);
            for(int j=0;j<n;++j) inverse[std::abs(word[j])-1]=(word[j]>0?j+1:-j-1);
            int known_four = target==5 ? 17 : 0;
            bool short_path=(target==6 && !reference) ? Cut(inverse).has_light_circuit(genus,previous_min) :
                girth_only ? Cut(inverse).within(genus,target-1,previous_min,true) :
                (Cut(word).within(genus,target-1,known_four) ||
                 Cut(inverse).within(genus,target-1,known_four));
            if(short_path) {
                ++rows[n].short_paths; continue;
            }
            ++rows[n].survivors;
            std::cout<<"SURVIVOR "<<n<<" word";
            for(int a:word) std::cout<<' '<<a;
            std::cout<<std::endl;
            if(stop) { finished=true; return; }
        }
    }
    void widths(const Rows &circles) {
        map.index_edges();
        Row balance(map.edges,-1), values(map.edges,1);
        for(int p:circles[0]) ++balance[map.edge[p]];
        auto routes=map.circuits();
        if(use_domains) {
            if ((*std::min_element(balance.begin(),balance.end())==0 &&
                 *std::max_element(balance.begin(),balance.end())>0) ||
                (*std::max_element(balance.begin(),balance.end())==0 &&
                 *std::min_element(balance.begin(),balance.end())<0)) return;
            for(auto &route:routes) for(int &p:route) p=map.edge[p];
            WidthDomains domains;
            if(!restrict_widths(routes,balance,previous_min,first,last,domains)) return;
            if(target==6 && !tighten_coordinates(domains)) return;
            if(list_spines) {
                std::cout<<"SPINE "<<seen.size()<<" edges";
                for(int p=0;p<int(map.mate.size());++p) if(p<map.mate[p])
                    std::cout<<' '<<map.vertex[p]<<' '<<map.vertex[map.mate[p]];
                std::cout<<" balance";
                for(int b:balance) std::cout<<' '<<b;
                std::cout<<std::endl;
                return;
            }
            domains.enumerate(domains.low,domains.high,[&](const Row &w) {
                gluings(circles,w,std::accumulate(w.begin(),w.end(),0));
            });
            return;
        }
        // Longer vertex-simple cycles already have enough positive weight.
        std::vector<Rows> checks(map.edges);
        for(Row route:routes) if(int(route.size())<previous_min) {
            for(int &p:route) p=map.edge[p];
            checks[*std::max_element(route.begin(),route.end())].push_back(route);
        }
        std::function<void(int,int,int)> choose=[&](int i,int assigned,int imbalance) {
            if(finished) return;
            if(i==map.edges) {
                if(assigned>=first && imbalance==0) gluings(circles,values,assigned);
                return;
            }
            for(int w=1;assigned+w+map.edges-i-1<=last;++w) {
                values[i]=w;
                bool ok=true;
                for(const auto &cycle:checks[i]) {
                    int sum=0; for(int e:cycle) sum+=values[e];
                    if(sum<previous_min) {ok=false; break;}
                }
                if(ok) choose(i+1,assigned+w,imbalance+w*balance[i]);
                if(finished) return;
            }
        };
        choose(0,0,0);
    }
    void accept() {
        auto circles=map.boundaries();
        if(circles.size()!=2) return;
        ++rooted;
        auto key=map.rooted_code(0);
        for(int d=1;d<int(map.mate.size());++d) key=std::min(key,map.rooted_code(d));
        if(seen.insert(key).second) widths(circles);
    }
    void pair_darts(int allocated,int capacity,int vertices_left,int excess) {
        if(finished) return;
        int p=0; while(p<allocated && map.mate[p]>=0) ++p;
        if(p==allocated) { if(p==capacity) accept(); return; }
        for(int q=p+1;q<allocated;++q) if(map.mate[q]<0) {
            map.mate[p]=q; map.mate[q]=p;
            pair_darts(allocated,capacity,vertices_left,excess);
            map.mate[p]=map.mate[q]=-1;
        }
        if(vertices_left>0) for(int extra=0;extra<=excess;++extra) {
            if(vertices_left==1 && extra!=excess) continue;
            int degree=3+extra;
            map.add_vertex(degree);
            map.mate[p]=allocated; map.mate[allocated]=p;
            pair_darts(allocated+degree,capacity,vertices_left-1,excess-extra);
            map.remove_vertex(allocated); map.mate[p]=-1;
        }
    }
    void run() {
        int rank=2*genus-1;
        for(int v=1;v<=2*rank-2 && !finished;++v) {
            int capacity=2*(rank+v-1),excess=capacity-3*v;
            for(int e=0;e<=excess && !finished;++e) {
                if(v==1 && e!=excess) continue;
                map.add_vertex(3+e);
                pair_darts(3+e,capacity,v-1,excess-e);
                map.remove_vertex(0);
            }
        }
        std::cout<<"CHARTS "<<seen.size()<<" rooted "<<rooted<<" complete "<<(!finished)<<std::endl;
        if(list_spines) return;
        for(int n=first;n<=last;++n) {
            const auto &r=rows[n];
            std::cout<<"ROW "<<n<<" widths "<<r.widths<<" shifts "<<r.shifts
                     <<" connected "<<r.connected<<" paths "<<r.short_paths<<" survivors "<<r.survivors<<std::endl;
        }
    }
};

int main(int argc,char **argv) {
    try {
        if(argc<4 || argc>5) throw std::runtime_error("genus_three GENUS FIRST LAST [first|four-dual|five|five-girth|six-girth|six-reference|six-spines]");
        int genus=std::stoi(argv[1]),first=std::stoi(argv[2]),last=std::stoi(argv[3]);
        std::string mode=argc==5 ? argv[4] : "";
        bool five=(mode=="five" || mode=="five-girth");
        bool six=mode=="six-girth" || mode=="six-reference" || mode=="six-spines";
        if((genus!=2 && genus!=3) || first<1 || first>last || last>(six ? 400 : 80)
            || (mode!="" && mode!="first" && mode!="four-dual" && !five && !six) || ((five || six) && genus!=3))
            throw std::runtime_error("invalid arguments");
        Census(genus,first,last,six ? 6 : (five ? 5 : 4),mode).run();
    } catch(const std::exception &e) {std::cerr<<e.what()<<std::endl;return 1;}
}
