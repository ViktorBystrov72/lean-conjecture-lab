// Cross-section bounds for a unit square tube at two distant elbows.
// See REMOTE_EXPOSURE.md for the proof.  Lengths and areas use scale
// 10^6, integrated bounds use 10^12. All comparisons are exact.
#define REMOTE_LAYERS_LIBRARY
#include "remote_layers.cpp"

namespace exposure {
using namespace remote;

constexpr I trialVolume=2250000, goal=S*trialVolume;
constexpr I firstPitch=445000, lowPitch=190000, widePitch=180000;
constexpr I turn=600000, offsetBound=1850000, yawFloor=2040000;
static_assert(trialVolume*firstPitch>S*S);
static_assert(4*W(S)*S*S*S < W(trialVolume)*trialVolume*(S*S-firstPitch*firstPitch));
static_assert(2*lowPitch*lowPitch<S*S-turn*turn);
static_assert(W(yawFloor*yawFloor-4*S*S)*(S*S-lowPitch*lowPitch)>
              W(yawFloor)*yawFloor*lowPitch*lowPitch);

I opening(I t, I k) {
    const I u=mulDown(t,k);
    if (u<yawFloor) throw std::logic_error("yaw range");
    return std::max<I>(0,up((2*S-root(u*u-4*S*S))*S,u));
}

// Width perpendicular to the chosen direction of the section comparison.
// For a bisecting direction without a pitch interval use the unit bound.
struct Exposure {
    I factor;
    bool usePitch;
    Interval q;
    I width(const Marker& m, I t) const {
        if (!usePitch) return S;
        const I gap=C-mulDown(m.kap.lo,t);
        const I b=std::min(S,m.kap.hi+2*mulUp(m.p.lo,gap));
        const I delta=2*gap+mulUp(m.p.hi,b);
        if (delta>=0 || b<0) throw std::logic_error("projection range");
        const I numerator=S+mulUp(mulDown(q.lo,m.inv.lo),delta);
        if (numerator<=0) return 0;
        return std::min(S,up(numerator*S,projection(q.hi)));
    }
    I value(const Marker& m, I k, I t) const {
        return mulUp(mulUp(opening(t,k),factor),width(m,t));
    }
};

// For an arbitrary projected normal having longitudinal coefficient in q,
// the maximum of the scalar bound occurs at an endpoint of q.
I stripWidth(const Marker& m, Interval q, I t) {
    const I delta=mulUp(2*C+m.p.hi,m.inv.hi)-2*t;
    auto endpoint=[&](I p){return up((S+mulUp(p,delta))*S,projection(p));};
    return std::max(endpoint(q.lo),endpoint(q.hi));
}

struct Mesh {
    int low,mid,high,tail;
    template<class F>
    I integral(const Marker& m, const Exposure& e, I k, F clip) const {
        I sum=0;
        auto block=[&](I a,I b,int steps,bool upper,bool use,bool span){
            if (a>=b) return;
            const bool transfer=use && e.factor>0;
            I left=transfer ? e.value(m,k,a) : 0;
            for (int i=0;i<steps;++i) {
                Layer layer{a+(b-a)*i/steps,a+(b-a)*(i+1)/steps,{},{}};
                clip(layer,upper,span);
                I vol=layer.integral();
                if (transfer) {
                    const I right=e.value(m,k,layer.b);
                    vol=std::min(vol,(layer.b-layer.a)*up(left+right,2));
                    left=right;
                }
                sum+=vol;
                if (sum>=goal) return;
            }
        };
        const I y=up(yawFloor*S,k),z=up(2110000*S,k),last=2*m.limit;
        block(0,m.limit,low,false,false,false);
        if (sum<goal) block(m.limit,y,mid,true,false,false);
        if (sum<goal) block(y,z,high,true,true,false);
        if (sum<goal) block(z,last,tail,true,true,true);
        return sum;
    }
};

Mesh levels(I size) {
    if (alternate) {
        if (size>380000) return {3,5,2,10};
        if (size>140000) return {4,7,3,15};
        if (size>44000) return {5,10,4,23};
        if (size>14000) return {7,15,5,31};
        return {10,20,7,51};
    }
    if (size>450000) return {2,4,1,9};
    if (size>150000) return {3,6,2,14};
    if (size>50000) return {4,9,3,20};
    if (size>15000) return {6,13,4,28};
    return {9,18,6,48};
}

enum class Stage { greatest, crossedMarks, offset, opposite, wideBound, sections };

struct Rule {
    Stage stage=Stage::sections;
    I factor=0;              // upper bound on sec(half-angle)
    bool usePitch=false;     // the chosen axis uses the first tested slab
    I extra=0;               // magnitude of an opposite signed slope
    I intercept=3*C/2;
    I maximum=lowPitch;
    bool sweep=false;
    int quadrant=0;
    bool swap=false;
    int sign=1;
    int sweepChart=0;
};

Vec oppositeRay(const Rule& r, Interval s) {
    // In the chart of the first tested slab, the other slope is on
    // the opposite side of the coordinate axis. Across a diagonal
    // either of the two axes can serve as the reference.
    Vec ray=unit(point(s.hi<0?r.extra:-r.extra),r.quadrant);
    if (r.swap) ray=unit(point(r.extra),r.quadrant+1);
    return r.sign>0 ? ray : -ray;
}

I layers(const Box& b,const Rule& rule,I size) {
    const Marker m(b[0],b[1]);
    const Slab own(m), first(m,unit(b[3],rule.quadrant),b[2]);
    const Vec ray=oppositeRay(rule,b[3]);
    const Slab second(m,ray,b[4]);
    const Exposure e{rule.factor,rule.usePitch,b[2]};
    const I top=rule.stage==Stage::wideBound ? b[2].hi : rule.maximum;
    const I k=projection(top);
    const bool tight=size<250000;
    return levels(size).integral(m,e,k,[&](Layer& L,bool high,bool inv){
        if (inv) m.span(L,k);
        own.add(L,m,high,tight,rule.intercept);
        first.add(L,m,high,tight,rule.intercept);
        if (rule.extra) {
            if (high) L.strip(ray,stripWidth(m,b[4],L.a),stripWidth(m,b[4],L.b));
            if (rule.stage==Stage::opposite) {
                second.add(L,m,high,tight,rule.intercept);
            } else {
                // Bound either choice of relative sign by removing the
                // marked transverse correction from the slab normal.
                auto relaxed=second;
                relaxed.normal=projection(b[4])*ray;
                relaxed.base+=mulUp(high?S:C,mulUp(m.p.hi,second.gradient.hi));
                relaxed.add(L,m,high,tight,rule.intercept);
            }
        }
        if (rule.sweep && high) {
            const I l=stripWidth(m,{0,top},L.a),r=stripWidth(m,{0,top},L.b);
            const int j=rule.stage==Stage::wideBound ? rule.sweepChart : rule.quadrant;
            for (I a : {400000,610000,800000}) {
                L.strip(unit(point(a),j),l,r);
                L.strip(unit(point(-a),j+1),l,r);
            }
            if (rule.stage==Stage::wideBound) L.strip(unit(point(S),j),l,r);
        }
    });
}

// The six coordinates of a box are the mark ratio and pitch, the test
// pitch and ratio, and optionally the second test pitch or the two
// offsets. The crossed calculation uses two consecutive ratio/pitch pairs.
struct Covering {
    I nodes=0,leaves=0,largest=0;

    bool run(Box b,const Rule& rule) {
        const auto method=rule.stage;
        if (method==Stage::greatest || method==Stage::wideBound) {
            b[1].hi=std::min(b[1].hi,b[2].hi);
            b[2].lo=std::max(b[1].lo,b[2].lo);
            if (b[1].lo>b[1].hi || b[2].lo>b[2].hi) return true;
        }
        if (method==Stage::crossedMarks && b[0].lo>b[2].hi) return true;
        ++nodes;
        Split split(b,{3,12,19,4,7,0});
        I value;
        if (method==Stage::greatest || method==Stage::offset) {
            split=Split(b,method==Stage::greatest ? std::array<I,6>{3,10,17,8,0,0}
                                                   : std::array<I,6>{3,9,16,3,0,0});
            const Marker m(b[0],b[1]);
            const Slab second(m,unit(b[3],rule.quadrant),b[2]);
            const bool tilt=method==Stage::greatest;
            const I k=projection(tilt?b[2].hi:lowPitch);
            const auto mesh=levels(split.size);
            value=markedSlab(m,second,k,!tilt || b[2].hi<=yawPitch,
                             split.size<300000,{mesh.low,mesh.mid,mesh.tail},goal,
                             tilt?3*C/2:b[4].hi);
            if (!tilt && value>=goal && split.size<=400000) {
                split=Split(b,{4,4,10,5,8,5});
                const auto fine=levels(split.size);
                value=absolute(m,second,b[4],b[5],k,{fine.low,fine.mid,fine.tail},goal);
            }
        } else if (method==Stage::crossedMarks) {
            split=Split(b,{3,7,3,7,0,0});
            const auto mesh=levels(split.size);
            value=crossed(Marker(b[0],b[1]),Marker(b[2],b[3],true),projection(lowPitch),
                          split.size<250000,{mesh.low,mesh.mid,mesh.tail},goal);
        } else {
            if (method==Stage::wideBound) split=Split(b,{3,11,18,7,0,0});
            if (method==Stage::opposite) split=Split(b,{3,12,19,4,16,0});
            value=layers(b,rule,split.size);
        }
        if (value<goal) {
            ++leaves;
            largest=std::max(largest,value);
            return true;
        }
        const int j=split.axis;
        if (split.size<2000 || j<0 || b[j].size()<2) {
            std::cerr<<"Unresolved: chart "<<rule.quadrant<<" transpose "<<rule.swap
                     <<" sign "<<rule.sign<<" factor "<<rule.factor<<" value "<<value
                     <<" after "<<nodes<<" boxes ";
            for (auto x:b) std::cerr<<'['<<x.lo<<','<<x.hi<<"] ";
            std::cerr<<'\n';
            return false;
        }
        const auto x=b[j];
        const I mid=alternate ? x.hi-x.size()/2 : x.mid();
        b[j].hi=mid;
        if (!run(b,rule)) return false;
        b[j]={mid,x.hi};
        return run(b,rule);
    }
    void check(Box b,const Rule& r) {
        if (!run(b,r)) throw std::runtime_error("unfinished cover");
    }
    void report(const std::string& name) const {
        if (!leaves || largest>=goal) throw std::logic_error("empty or invalid cover");
        std::cout<<name<<" "<<nodes<<" "<<leaves<<" "<<largest<<std::endl;
    }
};

void initial(int part) {
    Covering proof;
    Rule r;
    if (part==0) {
        r.stage=Stage::greatest;
        for (auto q : {Interval{yawPitch,firstPitch},Interval{lowPitch,yawPitch}})
            for (int j=0;j<4;++j) {
                r.quadrant=j;
                proof.check(Box{{{0,S},{0,q.hi},q,{-S,S},{},{}}},r);
            }
        proof.report("pitch");
    }
    if (part==1) {
        r.stage=Stage::crossedMarks;
        proof.check(Box{{{-turn,turn},{0,lowPitch},{-turn,turn},{0,lowPitch},{},{}}},r);
        proof.report("cross");
    }
    if (part==2) {
        r.stage=Stage::offset;
        for (int j=0;j<4;++j) {
            r.quadrant=j;
            proof.check(Box{{{0,S},{0,lowPitch},{0,lowPitch},point(S),
                              {offsetBound,3*C/2},{-2*S,2*S}}},r);
        }
        proof.report("offset");
    }
    if (part==3) {
        r.stage=Stage::opposite;
        r.intercept=offsetBound;
        r.extra=210000;
        for (int j=0;j<4;++j) for (bool swap:{false,true}) for (int sign:{-1,1}) {
            r.quadrant=j;
            r.swap=swap;
            r.sign=sign;
            proof.check(Box{{{0,S},{0,lowPitch},{0,lowPitch},point(S),{0,lowPitch},{}}},r);
        }
        proof.report("opposite");
    }
    if (part==4) {
        r.stage=Stage::wideBound;
        r.intercept=offsetBound;
        r.sweep=true;
        for (int j=0;j<4;++j) for (int side=0;side<2;++side) {
            r.quadrant=j;
            r.sweepChart=side;
            proof.check(Box{{{0,S},{0,lowPitch},{widePitch,lowPitch},{-S,S},{},{}}},r);
        }
        proof.report("wide-pitch");
    }
}

struct Case {
    I first,last,extra,factor;
    bool usePitch,tightOffset,wide;
};

constexpr Case tests[]={
    {600000,S,0,1078000,false,false,false},
    {400000,400000,0,1140000,true,false,false},
    {400000,400000,120000,1153000,false,false,false},
    {400000,400000,260000,1269000,false,false,false},
    {400000,400000,600000,1414214,false,false,false},
    {600000,600000,0,1266000,true,true,false},
    {530000,530000,120000,1311000,true,true,false},
    {S,S,0,1451000,true,true,true},
    {S,S,25000,1491000,true,true,true},
    {S,S,50000,1543000,true,true,true},
    {S,S,80000,1619000,true,true,true},
    {S,S,120000,1706000,true,true,true},
    {S,S,160000,1830000,true,true,true}
};

void sectionCover(int idx) {
    const auto job=tests[idx];
    Covering proof;
    Rule r;
    r.factor=job.factor;
    r.usePitch=job.usePitch;
    r.extra=job.extra;
    r.maximum=job.wide?widePitch:lowPitch;
    r.intercept=job.tightOffset?offsetBound:3*C/2;
    r.sweep=job.wide;
    for (int j=0;j<4;++j) for (int side:{1,-1}) {
        if (side<0 && job.wide && !job.extra) continue;
        r.quadrant=j;
        r.swap=job.wide && side<0;
        const Interval slope{job.first,job.last};
        const Interval direction=(job.wide || side>0) ? slope : -slope;
        proof.check(Box{{{0,S},{0,r.maximum},{0,r.maximum},direction,
                          {0,job.extra?r.maximum:0},{}}},r);
    }
    proof.report("case-"+std::to_string(idx+1));
}

constexpr int total=5+static_cast<int>(sizeof(tests)/sizeof(Case));
void certificate(int which) {
    for (int n=0;n<total;++n) {
        if (which>=0 && n!=which) continue;
        if (n<5) initial(n);
        else sectionCover(n-5);
    }
    if (which<0) std::cout<<"All caps below 9/4."<<std::endl;
}
} // namespace exposure

#ifndef REMOTE_EXPOSURE_LIBRARY
int main(int argc,char** argv) {
    try {
        int which=-1;
        for (int i=1;i<argc;++i) {
            std::string arg(argv[i]);
            if (arg=="--alternate") remote::alternate=true;
            else if (arg=="--part" && i+1<argc) {
                which=std::stoi(argv[++i]);
                if (which<0 || which>=exposure::total) return 2;
            } else return 2;
        }
        exposure::certificate(which);
        return 0;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<std::endl;
        return 1;
    }
}
#endif
