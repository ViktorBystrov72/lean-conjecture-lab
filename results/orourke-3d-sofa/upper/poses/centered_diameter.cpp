// Bound a long diameter centered in a slightly wider square tube.
#include <array>
#include <iostream>
#include <string_view>

#include "polar_interval.hpp"

using namespace polar_interval;
using I=Integer;

constexpr Bounds one{scale,scale}, root_half{707106,707107};
constexpr Bounds diameter{4350000,4373000}, H{2993000,3010000}, Z{895000,scale};
constexpr Bounds bottom_y{0,17000}, slack_x{0,17000};
constexpr std::array<I,80> radii{{
    684596,684358,683960,683403,682686,681810,680773,679576,
    678218,676699,675017,673173,671166,668995,666658,664156,
    661488,658651,655646,652471,649124,645605,641912,638043,
    633997,629772,625367,620779,616007,611048,605901,600562,
    595030,589302,583375,577247,570914,564373,557620,550653,
    543468,536061,528427,520563,512463,504123,495538,486703,
    477611,468257,458634,448736,438556,428085,417316,406240,
    394848,383130,371076,358674,345913,332779,319259,305338,
    291000,276227,261001,245302,229106,212390,195127,177288,
    158842,139753,119982,99486,78216,56119,33133,9190
}};

struct Interval {I lo,hi;};

I visible(Interval section,I hole) {
    return std::max<I>(0,section.hi-section.lo)
        -std::max<I>(0,std::min(section.hi,scale/2+hole)-std::max(section.lo,scale/2-hole));
}

I cell(Bounds a,Bounds b,Bounds sine,Bounds cosine,Bounds z_span,Bounds z_origin) {
    const Bounds u0=(a+b)*root_half,v0=(a-b)*root_half;
    const Bounds u=u0*cosine+v0*sine,v=v0*cosine-u0*sine;
    const Bounds zp=z_span/diameter;
    const Bounds x=one-slack_x-H+(u-zp*v)*root_half;
    const Bounds y=bottom_y-(u+zp*v)*root_half;
    const Bounds z=z_origin+sqrt(one-square(zp))*v;
    const Bounds norm=sqrt(square(a)+square(b));
    const I edge=sqrt(one-square(Bounds{norm.lo,norm.lo}/diameter)).hi;
    const I left=std::max({I(0),((-y)/H).lo,((-z)/z_span).lo,scale-edge});
    const I right=std::min({scale,((one-x)/H).hi,((one-z)/z_span).hi,edge});
    if(left>=right) return 0;
    const I lower_end=std::min(right,((one-y)/H).hi);
    const I upper_start=std::max(left,((-x)/H).lo);
    I hole=0;
    for (std::size_t i=0;i<radii.size();++i) {
        if(norm.hi<=radii[i]) hole=(i+1)*scale/320;
        else break;
    }
    if(lower_end>=upper_start) return visible({left,right},hole);
    return visible({left,lower_end},hole)+visible({upper_start,right},hole);
}

int main(int argc,char**argv) {
    const bool alternate=argc==2 && std::string_view(argv[1])=="--alternate";
    if (argc>1 && !alternate) return 1;
    const int mesh=alternate ? 127 : 101;
    const I rotation_step=alternate ? 11000 : 16000;
    const I difference_step=alternate ? 8000 : 10000;
    const I origin_step=alternate ? 17000 : 20000;
    constexpr I width=1010000;
    I largest=0;
    for (I z=Z.lo;z<Z.hi;z+=difference_step) {
        const Bounds z_span{z,std::min<I>(Z.hi,z+difference_step)};
        for (I shift=0;shift<scale-z;shift+=origin_step) {
            const Bounds z_origin{shift,std::min<I>(scale-z,shift+origin_step)};
            for (I s=-184000;s<184000;s+=rotation_step) {
                const Bounds sine{s,std::min<I>(184000,s+rotation_step)};
                Bounds cosine=sqrt(one-square(sine));
                cosine.lo=std::max<I>(cosine.lo,983000);
                I total=0;
                for(int i=0;i<mesh;++i) for(int j=0;j<mesh;++j) {
                    const Bounds a{down(i*width,mesh)-width/2,up((i+1)*width,mesh)-width/2};
                    const Bounds b{down(j*width,mesh)-width/2,up((j+1)*width,mesh)-width/2};
                    total+=cell(a,b,sine,cosine,z_span,z_origin);
                }
                const I normalized=up(Wide(total)*diameter.hi,mesh*mesh*scale);
                largest=std::max(largest,up(Wide(normalized)*width*width,scale*scale));
            }
        }
    }
    std::cout<<largest<<'/'<<scale<<'\n';
    return largest<1875000 ? 0 : 2;
}
