// Two half turns, including passages that use both outer arms at once.
// Run the pitch, sector and crossed-direction checks in remote_layers.cpp
// as well. See NEARBY.md for the remaining equal-axis estimate.
#define REMOTE_NEARBY
#define REMOTE_EXPOSURE_LIBRARY
#include "remote_exposure.cpp"

namespace nearby {
using namespace remote;
using exposure::Control;
using exposure::own;

// Compare sections along the horizontal axis of the material square.
// The two terms use a meeting on one half turn and a comparison of
// different outer walls at the two marks, respectively.
struct Reach {
    I sec, skew;
    Reach(I r,I cap) {
        sec=root(S*S+r*r)+1;
        skew=up(S*sec,S-mulUp(cap,r));
    }
    I width(I t,I k) const {
        return std::max(mulUp(sec,exposure::opening(t,k)),
            mulUp(skew,std::max<I>(0,C-mulDown(t,k)/2)));
    }
};

constexpr I divider=85000;
constexpr I ends[]={0,250000,400000,520000,650000,790000,900000,ratio};
static_assert(0<divider && divider<pitch && pitch<=exposure::lowPitch);
static_assert(trial==2300000 && ratio<S);

// The first two entries of a box describe the marked direction and
// pitch. The next pair is the pitch and slope of the directed test
// slab. Only the large-pitch case can use a third, undirected slab.
struct Comparison {
    I lower,upper;
    bool steep;
    I nodes=0,leaves=0,largest=0;
    int axis=0;

    I bound(const Box& b,I size) const {
        const Marker m(b[0],b[1]);
        const I cap=steep ? b[2].hi : divider;
        const I k=projection(cap);
        const Reach f(upper,cap);
        const auto mesh=exposure::levels(size);
        const Vec e{point(S),point(0)};
        const Control aux{unit(b[3],axis),b[2],Control::oriented};
        const Control more{perp(unit(b[5])),b[4],Control::eitherSign};
        const bool tight=size<170000;
        I total=0;
        auto step=[&](I l,I u,int n,bool wide,bool angle,bool span) {
            for (int i=0;i<n && total<target;++i) {
                Layer L{l+(u-l)*i/n,l+(u-l)*(i+1)/n,{},{}};
                if (span) m.span(L,k);
                own.add(L,m,wide,tight,3*C/2);
                aux.add(L,m,wide,tight,3*C/2);
                if (steep && lower) more.add(L,m,wide,tight,3*C/2);
                if (!angle) total+=L.integral();
                else {
                    const I a=f.width(L.a,k),z=f.width(L.b,k);
                    total+=std::min(exposure::truncatedIntegral(L,e,a,z),(L.b-L.a)*up(a+z,2));
                }
            }
        };
        const I y=exposure::yawStart(k),z=up(2110000*S,k);
        if (y<m.limit || y>z || z>2*m.limit) throw std::logic_error("level order");
        step(0,m.limit,mesh.low,false,false,false);
        step(m.limit,y,mesh.mid,true,false,false);
        step(y,z,mesh.high,true,true,false);
        step(z,2*m.limit,mesh.tail,true,true,true);
        return total;
    }

    void check(Box b) {
        if (steep) {
            for (int j : {1,4}) {
                b[j].hi=std::min(b[j].hi,b[2].hi);
                b[2].lo=std::max(b[2].lo,b[j].lo);
                if (b[j].lo>b[j].hi || b[2].lo>b[2].hi) return;
            }
        }
        ++nodes;
        const Split sp(b,{3,10,13,4,8,3});
        const I val=bound(b,sp.size);
        if (val<target) {
            ++leaves;
            largest=std::max(largest,val);
            return;
        }
        const int j=sp.axis;
        if (sp.size<2000 || j<0 || b[j].size()<2) {
            std::cerr<<"Unresolved: "<<lower<<" "<<upper<<" "<<steep<<" "<<axis<<" "<<val;
            for (auto x:b) std::cerr<<" ["<<x.lo<<','<<x.hi<<"]";
            std::cerr<<'\n';
            throw std::runtime_error("unfinished cover");
        }
        const auto x=b[j];
        const I mid=alternate ? x.hi-x.size()/2 : x.mid();
        b[j].hi=mid;
        check(b);
        b[j]={mid,x.hi};
        check(b);
    }

    void run() {
        if (lower<0 || lower>=upper || upper>ratio) throw std::logic_error("slope range");
        // At small slopes the additional direction is unnecessary.
        // A zero pitch on a coordinate axis just repeats a square wall.
        if (!lower && !steep) {
            check(Box{{{0,upper},{0,divider},point(0),point(0),{}, {}}});
        } else {
            for (axis=0;axis<4;++axis) {
                if (!steep && axis%2==0) continue;
                for (Interval val:{Interval{lower,upper},Interval{-upper,-lower}}) {
                    if (steep)
                        check(Box{{{0,upper},{0,pitch},{divider,pitch},{-S,S},
                                   {0,lower?pitch:0},lower?val:point(0)}});
                    else
                        check(Box{{{0,upper},{0,divider},{0,divider},val,{},{}}});
                    if (!lower) break;
                }
            }
        }
        if (!leaves || largest>=target) throw std::logic_error("empty or invalid cover");
        std::cout<<lower<<" "<<upper<<" "<<steep<<" "<<nodes<<" "<<leaves<<" "<<largest<<std::endl;
    }
};

void certificate() {
    for (std::size_t i=1;i<std::size(ends);++i)
        for (bool steep:{false,true})
            Comparison{ends[i-1],ends[i],steep}.run();
}
} // namespace nearby

#ifndef NEARBY_LIBRARY
int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--alternate") remote::alternate=true;
    else if (argc!=1) return 2;
    try {
        nearby::certificate();
        std::cout<<"Parallel caps below 23/10."<<std::endl;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
#endif
