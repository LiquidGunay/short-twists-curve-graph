// A floating-point pivot only proposes a multiplier. Every exclusion below
// uses integer inequalities checked against the actual cycles and balance.
#pragma once
#include <cmath>

struct WidthConstraint { Row positive, negative; int low, high; };

struct WidthDomains {
    std::vector<WidthConstraint> constraints;
    Row low, high;

    bool propagate(Row &lo,Row &hi) const {
        bool changed=true;
        while(changed) {
            changed=false;
            for(const auto &c:constraints) {
                int minimum=0,maximum=0;
                for(int e:c.positive) {minimum+=lo[e];maximum+=hi[e];}
                for(int e:c.negative) {minimum-=hi[e];maximum-=lo[e];}
                if(minimum>c.high || maximum<c.low) return false;
                auto restrict=[&](int e,int a,int b) {
                    int l=std::max(lo[e],a),h=std::min(hi[e],b);
                    if(l!=lo[e] || h!=hi[e]) changed=true;
                    lo[e]=l;hi[e]=h;
                    return l<=h;
                };
                for(int e:c.positive)
                    if(!restrict(e,c.low-maximum+hi[e],c.high-minimum+lo[e])) return false;
                for(int e:c.negative)
                    if(!restrict(e,minimum+hi[e]-c.high,maximum+lo[e]-c.low)) return false;
            }
        }
        return true;
    }

    void enumerate(Row lo,Row hi,const std::function<void(const Row&)> &visit) const {
        if(!propagate(lo,hi)) return;
        int best=-1;
        for(int e=0;e<int(lo.size());++e) if(lo[e]<hi[e] &&
                (best<0 || hi[e]-lo[e]<hi[best]-lo[best])) best=e;
        if(best<0) {visit(lo);return;}
        int middle=(lo[best]+hi[best])/2;
        Row left=hi;left[best]=middle;
        enumerate(lo,left,visit);
        lo[best]=middle+1;enumerate(lo,hi,visit);
    }
};

using Tableau = std::vector<std::vector<double>>;

// The slack columns give an initial feasible basis. Callers validate the
// rounded proposal using their own integer inequality before pruning.
inline Row propose_multipliers(Tableau &tab,Row basis,int dual_vars,int iterations) {
    int edges=int(basis.size()),vars=dual_vars+edges;
    for(int iteration=0;iteration<iterations;++iteration) {
        int enter=0;
        while(enter<vars && tab[edges][enter]>=-1e-9) ++enter;
        if(enter==vars) break;
        int leave=-1;
        for(int i=0;i<edges;++i) if(tab[i][enter]>1e-9) {
            if(leave<0) {leave=i;continue;}
            double a=tab[i][vars]/tab[i][enter],b=tab[leave][vars]/tab[leave][enter];
            if(a<b-1e-9 || (std::abs(a-b)<1e-9 && basis[i]<basis[leave])) leave=i;
        }
        if(leave<0) break;
        double pivot=tab[leave][enter];
        for(double &x:tab[leave]) x/=pivot;
        for(int i=0;i<=edges;++i) if(i!=leave) {
            double a=tab[i][enter];
            for(int j=0;j<=vars;++j) tab[i][j]-=a*tab[leave][j];
        }
        basis[leave]=enter;
    }
    Row multiplier(dual_vars);
    for(int i=0;i<edges;++i) if(basis[i]<dual_vars && std::isfinite(tab[i][vars])) {
        double bounded=std::clamp(tab[i][vars],0.,10.);
        multiplier[basis[i]]=int(std::round(3600*bounded));
    }
    return multiplier;
}

inline bool restrict_widths(const Rows &cycles,const Row &balance,int t,int first,int last,WidthDomains &out) {
    int edges=int(balance.size()),count=int(cycles.size()),vars=count+2+edges;
    Tableau tab(edges+1,std::vector<double>(vars+1));
    Row basis(edges); int balance_sum=std::accumulate(balance.begin(),balance.end(),0);
    for(int e=0;e<edges;++e) {
        basis[e]=count+2+e;tab[e][basis[e]]=1;tab[e][vars]=1;
        tab[e][count]=balance[e];tab[e][count+1]=-balance[e];
    }
    for(int j=0;j<count;++j) {
        for(int e:cycles[j]) tab[e][j]=1;
        tab[edges][j]=int(cycles[j].size())-t;
    }
    tab[edges][count]=balance_sum;tab[edges][count+1]=-balance_sum;
    Row multiplier=propose_multipliers(tab,basis,count+2,150);
    // For positive widths put x_e=w_e-1. The dual constraints require the
    // total load on each x_e to be <= den. Increase den until all are valid.
    int balance_multiplier=multiplier[count]-multiplier[count+1];
    int objective=-balance_multiplier*balance_sum;
    Row load(edges);
    for(int e=0;e<edges;++e) load[e]=balance_multiplier*balance[e];
    for(int j=0;j<count;++j) {
        objective+=multiplier[j]*(t-int(cycles[j].size()));
        for(int e:cycles[j]) load[e]+=multiplier[j];
    }
    int den=std::max(3600,*std::max_element(load.begin(),load.end()));
    int slack=den*(last-edges)-objective;
    if(slack<0) return false;
    out.low.assign(edges,1);out.high.assign(edges,last-edges+1);
    for(int e=0;e<edges;++e) if(load[e]<den)
        out.high[e]=std::min(out.high[e],1+slack/(den-load[e]));
    for(int j=0;j<count;++j) {
        int upper=multiplier[j] ? std::min(last,t+slack/multiplier[j]) : last;
        out.constraints.push_back({cycles[j],{},t,upper});
    }
    Row all(edges);std::iota(all.begin(),all.end(),0);
    out.constraints.push_back({all,{},first,last});
    Row plus,minus;
    for(int e=0;e<edges;++e) {
        if(balance[e]==1) plus.push_back(e);
        if(balance[e]==-1) minus.push_back(e);
    }
    out.constraints.push_back({plus,minus,0,0});
    return true;
}
