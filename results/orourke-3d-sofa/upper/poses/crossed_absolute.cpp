// Absolute two-diagonal mask and universal chord-gap certificate.
#include <array>
#include <iostream>
#include <string>
#include <vector>
#include "bridge_absolute.hpp"

using namespace polar_interval;
namespace ba=bridge_absolute;

struct Frame {
    Bounds gu,gv,mu,mv,c;
    ba::Linear slab;
};

Frame frame(Bounds roll,Bounds pitch,bool swap) {
    const Bounds cos=ba::one/sqrt(ba::one+square(roll));
    const Bounds sin=cos*roll;
    const Bounds hx=swap?sin:cos, hy=swap?cos:sin;
    const Bounds factor=sqrt(ba::one+square(pitch));
    const Bounds k=ba::one/factor;
    return {factor*hx,factor*hy,-pitch*hy,pitch*hx,ba::root_two*factor,
            {pitch*k,-k*hy,k*hx}};
}

struct Placement{
    Bounds span1,span2,center,offset1,offset2;
};
struct Affine {
    Bounds u,v,bias;
    Bounds evaluate(Bounds x, Bounds y) const {
        return u*x+v*y+bias;
    }
};
struct Mark {
    std::array<ba::Row,4> shared;
    std::array<ba::Row,2> windows;
    Affine gap_lo,gap_hi, gap_radius, midpoint;
};

Mark mask(const Frame& f,Bounds span,Bounds center,Bounds offset,Integer reach) {
    const auto wall=[&](ba::Linear form,Bounds bias){return ba::outward(form,bias,reach);};
    const Bounds h=span*ba::half;
    const Affine lo{f.mu-f.gu,f.mv-f.gv,center-h}, hi{f.mu+f.gu,f.mv+f.gv,center+h};
    return {{wall({ba::one,-lo.u,-lo.v},-lo.bias),
             wall({-ba::one,hi.u,hi.v},hi.bias),
             wall(f.slab,ba::half+offset),wall(ba::reverse(f.slab),ba::half-offset)},
            {wall({-ba::one,lo.u,lo.v},lo.bias+f.c),
             wall({ba::one,-hi.u,-hi.v},f.c-hi.bias)},
            {lo.u,lo.v,lo.bias+f.c},{hi.u,hi.v,hi.bias-f.c},
            {f.gu,f.gv,h-f.c},{f.mu,f.mv,center}};
}

ba::Segment gap(const Mark& m,Bounds u,Bounds v) {
    return {m.gap_lo.evaluate(u,v).hi,m.gap_hi.evaluate(u,v).lo};
}

constexpr Integer gap_step=2000;

Integer cap(const Frame& f,const Frame& g,const Placement& p,int mesh,const std::vector<Integer>& envelope) {
    const Integer reach=up(p.span1.hi+ba::magnitude(f.gu)+ba::magnitude(f.gv)+ba::magnitude(f.mu)+ba::magnitude(f.mv),2);
    const auto first=mask(f,p.span1,{0,0},p.offset1,reach);
    const auto second=mask(g,p.span2,p.center,p.offset2,reach);
    const Affine center_difference{second.midpoint.u-first.midpoint.u,
                                   second.midpoint.v-first.midpoint.v,
                                   second.midpoint.bias-first.midpoint.bias};
    Integer sum=0;
    for (int i=0;i<mesh;++i) for(int j=0;j<mesh;++j) {
        const Bounds u{down(i*scale,mesh)-scale/2,up((i+1)*scale,mesh)-scale/2};
        const Bounds v{down(j*scale,mesh)-scale/2,up((j+1)*scale,mesh)-scale/2};
        ba::Segment common{-reach,reach};
        for (auto row:first.shared) common=ba::clip(common,row,u,v);
        for (auto row:second.shared) common=ba::clip(common,row,u,v);
        ba::Pieces union_mask;
        for (auto a:first.windows) {
            const auto side=ba::clip(common,a,u,v);
            for (auto b:second.windows)
                union_mask.add(ba::clip(side,b,u,v));
        }
        union_mask.merge();
        const Integer raw=union_mask.length();
        if (raw==0) continue;
        const auto h1=gap(first,u,v),h2=gap(second,u,v);
        const Integer inward=h1.length()+h2.length()-ba::intersect(h1,h2).length();
        const Integer a=std::max<Integer>(0,first.gap_radius.evaluate(u,v).lo);
        const Integer b=std::max<Integer>(0,second.gap_radius.evaluate(u,v).lo);
        const Integer separation=min_abs(center_difference.evaluate(u,v));
        const Integer by_lengths=std::min(2*(a+b),std::max(2*std::max(a,b),a+b+separation));
        const Integer excluded=std::max(inward,by_lengths);
        const Integer chord=envelope[std::min<std::size_t>(envelope.size()-1,excluded/gap_step)];
        sum+=std::min(raw,std::max({f.c.hi,g.c.hi,chord}));
    }
    return up(sum,mesh*mesh);
}

int main(int argc,char**argv) {
    bool alternate = false, saved = false;
    for (int i=1;i<argc;++i) {
        const std::string option = argv[i];
        if (option=="--alternate") alternate = true;
        else if (option=="--saved-placement") saved = true;
        else return 1;
    }
    constexpr Integer target = 2350000;
    const int mesh = alternate ? 53 : 42;
    const Bounds roll{450000,500100},pitch{-25000,25000};
    const Frame f=frame(roll,pitch,false),g=frame(roll,pitch,true);
    const auto norm=[](Bounds u,Bounds v){return ba::magnitude(u)+ba::magnitude(v);};
    const Integer a=up(norm(g.mu-g.gu-f.mu+f.gu,g.mv-g.gv-f.mv+f.gv),2);
    const Integer b=up(norm(g.mu+g.gu-f.mu-f.gu,g.mv+g.gv-f.mv-f.gv),2);
    const Bounds s1{target,2*f.c.hi+norm(f.gu,f.gv)},s2{target,2*g.c.hi+norm(g.gu,g.gv)};
    const Integer reach=up(s1.hi+norm(f.gu,f.gv)+norm(f.mu,f.mv),2);
    const Integer offset1=scale/2+ba::row_range(f.slab,reach);
    const Integer offset2=scale/2+ba::row_range(g.slab,reach);
    const Integer j=up(a+b,2);
    std::vector<Placement> pending{{s1,s2,{-j,j},{-offset1,offset1},{-offset2,offset2}}};
    std::vector<Integer> envelope;
    for (Integer gap=0;gap<=6*scale;gap+=gap_step) envelope.push_back(ba::chord_capacity(gap));
    const std::array<int,5> weights=mesh%2==0?std::array<int,5>{1,1,3,4,4}:std::array<int,5>{1,1,4,4,4};
    const std::array<Bounds,2> halves{{{-25000,0},{0,25000}}};
    const std::array<Frame,2> first_halves{frame(roll,halves[0],false),frame(roll,halves[1],false)};
    const std::array<Frame,2> second_halves{frame(roll,halves[0],true),frame(roll,halves[1],true)};
    const auto split_cap = [&](const Placement& p) {
        Integer high = 0;
        for (const auto& first : first_halves) for (const auto& second : second_halves)
            high = std::max(high,cap(first,second,p,mesh,envelope));
        return high;
    };
    if (saved) {
        const std::array<Placement,2> recorded{{
            {{3519259,3520161},{3520161,3521063},{271967,272232},{16530,16836},{16530,16836}},
            {{3418211,3419113},{3425428,3426330},{135983,136248},{20511,20817},{19593,19899}}}};
        Integer largest = 0;
        for (const Placement& p : recorded) {
            const Integer value = split_cap(p);
            largest = std::max(largest,value);
            std::cout << "Saved placement upper volume " << value << '/' << scale
                      << ", undivided " << cap(f,g,p,mesh,envelope) << '/' << scale << ".\n";
        }
        return largest<target ? 0 : 2;
    }
    Integer seen=0,peak=0,refined=0;
    while(!pending.empty()){
        Placement p=pending.back();
        pending.pop_back();
        ++seen;
        const Bounds delta=(p.span2-p.span1)*ba::half;
        if(min_abs(p.center-delta)>a || min_abs(p.center+delta)>b) continue;
        Integer v=cap(f,g,p,mesh,envelope);
        if(v<target){peak=std::max(peak,v);continue;}
        const std::array<Bounds*,5> axes{&p.span1,&p.span2,&p.center,&p.offset1,&p.offset2};
        int split=0;
        const auto width=[&](int i){return weights[i]*(axes[i]->hi-axes[i]->lo);};
        for(int i=1;i<5;++i)if(width(i)>width(split)) split=i;
        if (width(split)<=220000) {
            v = std::min(v,split_cap(p));
            if(v<target){peak=std::max(peak,v);++refined;continue;}
        }
        if(seen%8192==0) std::clog<<"Visited "<<seen<<" pending "<<pending.size()<<" cap "<<v<<'\n';
        Bounds& next=*axes[split];
        if(next.hi-next.lo<=400){
            std::cerr<<"Unresolved cap "<<v<<" at "<<seen<<" boxes\n";
            for(auto x:axes) std::cerr<<x->lo<<','<<x->hi<<' ';
            std::cerr<<'\n';
            return 2;
        }
        const auto hi=next.hi,mid=(next.lo+hi)/2;
        next.hi=mid;
        pending.push_back(p);
        next={mid,hi};
        pending.push_back(p);
    }
    std::cout<<seen<<" placement boxes, using angle splits on "<<refined<<", upper volume "<<peak<<"/1000000\n";
}
