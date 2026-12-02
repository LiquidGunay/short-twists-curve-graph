// Coordinate bounds certified by nonnegative integer sums of the actual
// cycle, balance and circumference inequalities. No floating-point value
// can exclude a width without the separate integer residual calculation.
#pragma once
#include <cstdint>

inline bool tighten_coordinates(WidthDomains &box) {
    if(!box.propagate(box.low,box.high)) return false;
    const int edges=int(box.low.size()), count=2*int(box.constraints.size());
    Rows a(count,Row(edges));
    Row rhs(count);
    for(int i=0;i<count/2;++i) {
        const auto &c=box.constraints[i];
        for(int e:c.positive) a[2*i][e]=1;
        for(int e:c.negative) a[2*i][e]=-1;
        for(int e=0;e<edges;++e) a[2*i+1][e]=-a[2*i][e];
        rhs[2*i]=c.low; rhs[2*i+1]=-c.high;
    }
    const int vars=count+edges, scale=3600;
    for(int k=0;k<edges;++k) for(bool upper:{false,true}) {
        // z_j=w_j-low_j, except that an upper-bound search takes
        // z_k=high_k-w_k. Each z_j lies in [0,high_j-low_j].
        Row offset=box.low, signs(edges,1), bound=rhs, basis(edges);
        if(upper) {offset[k]=box.high[k]; signs[k]=-1;}
        Tableau tab(edges+1,std::vector<double>(vars+1));
        for(int e=0;e<edges;++e) {
            basis[e]=count+e;
            tab[e][basis[e]]=1; tab[e][vars]=int(e==k);
            for(int j=0;j<count;++j) {
                tab[e][j]=a[j][e]*signs[e];
                bound[j]-=a[j][e]*offset[e];
            }
        }
        for(int j=0;j<count;++j) tab[edges][j]=-bound[j];
        Row multiple=propose_multipliers(tab,basis,count,600);
        std::int64_t lhs=0;
        for(int j=0;j<count;++j) lhs+=std::int64_t(multiple[j])*bound[j];
        // Adding the inequalities gives load*z >= lhs. Any excess
        // over scale*z_k is bounded by the remaining coordinate ranges.
        for(int e=0;e<edges;++e) {
            int excess=(e==k ? -scale : 0);
            for(int j=0;j<count;++j) excess+=multiple[j]*a[j][e]*signs[e];
            if(excess>0) lhs-=std::int64_t(excess)*(box.high[e]-box.low[e]);
        }
        if(lhs<=0) continue;
        const auto gain=(lhs+scale-1)/scale;
        if(gain>box.high[k]-box.low[k]) return false;
        if(upper) box.high[k]-=int(gain); else box.low[k]+=int(gain);
    }
    return true;
}
