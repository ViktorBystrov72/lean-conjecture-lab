// Cross-section bounds for a unit square tube at two distant elbows.
// See REMOTE_EXPOSURE.md for the proof.  Lengths and areas use scale
// 10^6, integrated bounds use 10^12. All comparisons are exact.
#define REMOTE_LAYERS_LIBRARY
#include "remote_layers.cpp"

namespace exposure {
using namespace remote;

constexpr I trialVolume=2190000, goal=S*trialVolume;
constexpr I firstPitch=460000, lowPitch=240000, narrowRatio=360000;
constexpr I turn=900000, adverse=540000, crossFactor=1063000;
static_assert(trialVolume*firstPitch>S*S);
static_assert(2*W(S)*S*S*S < W(trialVolume)*trialVolume*(S*S-firstPitch*firstPitch));
static_assert(3*firstPitch*firstPitch<S*S);
static_assert(2*lowPitch*lowPitch<S*S-turn*turn);
static_assert(crossFactor*crossFactor>=S*S+narrowRatio*narrowRatio);
static_assert(lowPitch<=240000);

// The strict inequality (2 k^2 - 1)t^2 > 4 ensures that the second
// endpoint of the yaw interval is reached. k is a lower bound.
I yawStart(I k) {
    const I r=root(2*k*k-S*S);
    if (!r) throw std::logic_error("yaw denominator");
    return 2*S*S/r+1;
}

I openingLow(I t, I k) {
    const I u=mulUp(t,k);
    return std::max<I>(0,down((2*S-root(u*u-4*S*S)-1)*S,u));
}

I opening(I t, I k) {
    const I u=mulDown(t,k);
    if (u<2*S) throw std::logic_error("yaw range");
    return std::max<I>(0,up((2*S-root(u*u-4*S*S))*S,u));
}

// Width perpendicular to the chosen direction of the section comparison.
// Use the unit bound if the chosen axis has no tested pitch interval.
struct Exposure {
    I factor;
    bool usePitch;
    Interval q;
    Vec axis;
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
};

// For an arbitrary projected normal having longitudinal coefficient in q,
// the maximum of the scalar bound occurs at an endpoint of q.
I stripWidth(const Marker& m, Interval q, I t) {
    const I delta=mulUp(2*C+m.p.hi,m.inv.hi)-2*t;
    auto endpoint=[&](I p){return up((S+mulUp(p,delta))*S,projection(p));};
    return std::max(endpoint(q.lo),endpoint(q.hi));
}

// In doubled coordinates the two copies of P are shifted by ±length*e.
// Round the cuts into their intersection so the subtracted area is safe.
I truncatedArea(const Polygon& p, Vec e, I length) {
    if (length<0) throw std::logic_error("negative chord limit");
    if (!length) return 0;
    Polygon inner;
    for (int i=0;i<p.count;++i) {
        Line a=p.lines[i];
        if (i<4) { a.x*=S; a.y*=S; a.c*=S; } // original square uses unit normals
        const I dot=(point(a.x)*e.x+point(a.y)*e.y).mag();
        const I rhs=a.c-mulUp(length,dot);
        if (rhs<0) return p.area(); // a zero lower bound suffices
        inner.cut(a.x,a.y,rhs);
    }
    // Both area kernels round up less than one unit per edge.
    return p.area()-std::max<I>(0,inner.area()-inner.count);
}

I truncatedIntegral(const Layer& layer, Vec e, I a, I b) {
    if (a<b) throw std::logic_error("increasing chord limit");
    const I L=truncatedArea(layer.left,e,a);
    if (!L) return 0;
    const I M=std::min(L,truncatedArea(layer.middle,e,up(a+b,2)));
    return (layer.b-layer.a)*(pairCap(L,M));
}

// Divide (6) by lambda before taking interval bounds. Below the
// one-window threshold use the upper gradient, above it the lower one.
// The correction in rhs pays for the possible change in gradient.
struct Control {
    Vec n;
    Interval q;
    enum Kind { marked, oriented, eitherSign } kind;

    void add(Layer& L, const Marker& m, bool high, bool tight, I d) const {
        const bool own=kind==marked;
        if (L.paired) {
            const Interval tilt=own ? m.p : q*m.inv;
            const Vec a=tilt*m.h;
            Vec v=own ? m.v : projection(q)*n;
            I cap=own ? m.kap.hi : S;
            if (kind==oriented) v=v+(tilt*m.p)*m.v;
            if (kind==eitherSign) cap+=mulUp(tilt.hi,mulUp(m.p.hi,C));
            L.cut(v-a,{cap,cap},false);
            L.cut(-v-a,{cap,cap},false);
            return;
        }
        const I radius=high ? C : d+up(m.h.x.mag()+m.h.y.mag(),2);
        const Interval rho=own ? m.p : q*reciprocal(projection(q))*m.inv;
        const I g=high ? rho.lo : rho.hi;
        const I loss=own ? 0 : mulUp(high?S:C,m.p.hi);
        I base=own ? m.kap.hi : up(S*S,projection(high?q.lo:q.hi));
        Vec v=own ? m.v : n;
        if (kind==oriented) v=v+(point(g)*m.p)*m.v;
        if (kind==eitherSign) base+=mulUp(g,loss);
        // On a low block 2(d-kappa*t) dominates the correction
        // for every z in the doubled square.
        if (!high && 2*d<2*mulUp(m.kap.hi,L.b)+loss)
            throw std::logic_error("low gradient range");
        auto rhs=[&](I t) {
            const I kt=mulDown(m.kap.lo,t);
            const I err=high ? std::max<I>(0,2*C-2*kt+loss+(own?0:q.hi)) : 0;
            return base+2*mulUp(g,radius-kt)+mulUp(rho.size(),err);
        };
        const Width w{rhs(L.a),rhs(L.b)};
        const Vec a=point(g)*m.h;
        if (high || tight) {
            L.cut(v+a,w);
            L.cut(v-a,w);
            if (!high) {
                L.cut(v+Vec{a.x,-a.y},w);
                L.cut(v-Vec{a.x,-a.y},w);
            }
        } else L.cut(v,w);
    }
};

constexpr Control own{{},{},Control::marked};

// In the marked basis, accumulate the vertical projection from the left.
// The two end margins sum to gain*phi + slope*max(0, W-phi).
struct Band {
    I gain=0, slope=0;

    Band(const Exposure& e, const Marker& m) {
        if (!e.factor) return;
        const I f=e.factor;
        const I t=root(f*f-S*S)+1;
        const I c=std::clamp((m.h.x*e.axis.x+m.h.y*e.axis.y).near(),S*S/f,S);
        const I s=projection(c)+1;
        gain=up(2*t*S,S+mulDown(f,c));
        // Evaluate at the enlarged sine first. Only then round the
        // denominator down. Both ratios increase with the angle.
        if (mulUp(t,s)>c)
            slope=up((mulUp(t,s)-c)*S,s+mulDown(t-1,c));
    }
    I cap(const Marker& m, I t, I k) const {
        const I a=opening(t,k);
        const I d=std::max<I>(0,spanWidth(t,k,m.kap.lo)-openingLow(t,k));
        const I b=std::min(S,m.kap.hi+2*mulUp(m.p.lo,C-mulDown(m.kap.lo,t)));
        if (b<0) throw std::logic_error("marked width");
        return mulUp(a,b)+mulUp(d,mulUp(gain,a)+mulUp(slope,d));
    }
};

struct Mesh {
    int low,mid,high,tail;

    template<class F>
    I integral(const Marker& m, const Exposure& e, I k, F clip) const {
        const Band band(e,m);
        I sum=0;
        auto block=[&](I a, I b, int steps, bool upper, bool use, bool span) {
            if (a>=b) return;
            const bool transfer=use && e.factor>0;
            I left=transfer ? mulUp(e.factor,opening(a,k)) : 0;
            for (int i=0;i<steps;++i) {
                Layer layer{a+(b-a)*i/steps,a+(b-a)*(i+1)/steps,{},{}};
                clip(layer,upper,span);
                const I u=layer.a,v=layer.b;
                I vol;
                if (transfer) {
                    const I right=mulUp(e.factor,opening(v,k));
                    vol=truncatedIntegral(layer,e.axis,left,right);
                    const I l=mulUp(left,e.width(m,u)),r=mulUp(right,e.width(m,v));
                    vol=std::min(vol,(v-u)*up(l+r,2));
                    if (span) {
                        const I cap=up(band.cap(m,u,k)+band.cap(m,v,k),2);
                        vol=std::min(vol,(v-u)*cap);
                    }
                    left=right;
                } else vol=layer.integral();
                sum+=vol;
                if (sum>=goal) return;
            }
        };
        const I y=yawStart(k),z=up(2110000*S,k),last=2*m.limit;
        if (y<m.limit || z<y || last<z) throw std::logic_error("level ordering");
        block(0,2*m.limit-y,low,false,false,false);
        if (sum<goal) sum+=pairedBand(m.limit,y-m.limit,mid,clip);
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

// On a short arc use both marked spans, in their original order.
// The second direction is measured from the vertical axis.
I crossedArc(const Marker& a, const Marker& b, bool tight, Mesh mesh) {
    Marker m=a;
    m.limit=std::max(a.limit,b.limit);
    const I k=projection(lowPitch);
    const Exposure e{crossFactor,false,{},{point(S),point(0)}};
    return mesh.integral(m,e,k,[&](Layer& L, bool high, bool span) {
        if (span) {
            a.span(L,k);
            b.span(L,k);
        }
        own.add(L,a,high,tight,a.corner());
        own.add(L,b,high,tight,b.corner());
        if (high) {
            const Vec diff=a.inv*a.h-b.inv*b.h;
            const I u=mulUp(C,a.inv.hi+b.inv.hi);
            L.strip(diff,u-L.a,u-L.b);
        }
    });
}

enum class Stage { greatest, crossedMarks, opposite, steep, sections };

struct Case {
    I first,last,extra,factor,axisSlope;
    bool diagonal,wide;
    I pivot;
};

constexpr Case tests[]={
    {turn,S,0,1063000,0,false,false,111000},
    {360000,360000,0,1033000,131000,false,false,85000},
    {360000,360000,120000,1078000,0,false,false,108000},
    {400000,400000,0,1051000,194000,false,false,96000},
    {550000,550000,0,1112000,346000,false,false,106000},
    {400000,400000,120000,1153000,271900,false,false,121000},
    {400000,400000,260000,1269000,123100,false,false,125000},
    {400000,400000,600000,1414214,0,false,false,125000},
    {600000,600000,0,1266000,600000,true,false,122000},
    {600000,600000,120000,1504000,363000,true,false,132000},
    {S,S,0,1444000,S,true,true,125000},
    {S,S,20000,1491000,S,true,true,131000},
    {S,S,50000,1561000,S,true,true,135000},
    {S,S,90000,1661000,S,true,true,138000},
    {S,S,140000,1803000,S,true,true,141000},
    {S,S,200000,2024000,S,true,true,140000},
    {S,S,275000,2349000,S,true,true,142000},
    {S,S,360000,2820000,S,true,true,147000},
    {S,S,450000,3494000,S,true,true,150000}
};

struct Rule {
    Stage stage=Stage::sections;
    Case job{};
    int quadrant=0;  // directed normal at the tested pitch
    int chart=0;     // reference for the compulsory rays
    int side=1;      // reflection in the reference axis
    int sign=1;      // directed adverse normal in the third exclusion

    bool narrow() const { return job.first!=job.last; }
    bool swap() const { return job.wide && side<0; }
    I orient(I slope) const { return job.wide ? slope : side*slope; }
    Interval firstSlope() const {
        const Interval s{job.first,job.last};
        return orient(1)>0 ? s : -s;
    }
    Vec diagonal() const { return unit(point(orient(S)),chart); }
    Vec oppositeRay() const {
        Vec ray=swap() ? unit(point(job.extra),chart+1)
                       : unit(point(-orient(job.extra)),chart);
        return sign>0 ? ray : -ray;
    }
    Vec axis() const {
        if (narrow()) return {point(S),point(0)};
        return perp(unit(point(orient(job.axisSlope)),chart));
    }
};

// In the regular cover the oriented slab is the first required one.
// For a steep box it realizes P instead. In that case coordinate 5
// stores the pitch of the first required slab, independently of P.
I layers(const Box& b, const Rule& r, I size) {
    const Marker m(b[0],b[1]);
    const auto& job=r.job;
    const bool steep=r.stage==Stage::steep;
    const bool opposite=r.stage==Stage::opposite;
    const I top=steep ? b[2].hi : job.pivot;
    const I k=projection(top), d=m.corner();
    const bool tight=size<250000;
    const Control test{unit(b[3],r.quadrant),b[2],Control::oriented};
    const Control other{r.oppositeRay(),b[4],opposite ? Control::oriented : Control::eitherSign};
    const Vec first=unit(r.firstSlope(),r.chart);
    const Vec supplement=job.wide ? unit(point(-400000),r.chart+1) : r.diagonal();
    const Control last{steep ? first : supplement,b[5],Control::eitherSign};
    const Exposure e{job.factor,!r.narrow() && job.first==job.axisSlope,
                     steep ? b[5] : b[2],r.axis()};
    // The marked direction itself belongs to the arc. The absolute
    // value allows either orientation of the axis.
    if (e.factor && mulUp(e.factor,(e.axis.x*m.h.x+e.axis.y*m.h.y).mag())<S)
        return 0;
    return levels(size).integral(m,e,k,[&](Layer& L, bool high, bool span) {
        if (span) m.span(L,k);
        own.add(L,m,high,tight,d);
        test.add(L,m,high,tight,d);
        if (job.extra) {
            if (high) L.strip(other.n,stripWidth(m,b[4],L.a),stripWidth(m,b[4],L.b));
            other.add(L,m,high,tight,d);
        }
        if (steep || (!opposite && job.diagonal)) last.add(L,m,high,tight,d);
        if (!high) return;
        const I l=stripWidth(m,{0,top},L.a), h=stripWidth(m,{0,top},L.b);
        if (opposite) {
            // Only the side actually swept up to the diagonal is needed.
            for (I s : {300000,570000,800000})
                L.strip(r.swap() ? unit(point(-s),r.chart+1) : unit(point(s),r.chart),l,h);
            return;
        }
        if (steep && !r.narrow()) L.strip(first,l,h);
        if (job.wide) {
            for (I s : {I(400000),I(610000),I(800000)}) {
                L.strip(unit(point(s),r.chart),l,h);
                L.strip(unit(point(-s),r.chart+1),l,h);
            }
        } else if (job.diagonal) {
            L.strip(r.diagonal(),l,h);
        }
    });
}

// The usual coordinates are (mark ratio, p, test pitch, test ratio,
// extra pitch, last pitch). Only the pair of marks uses different slots.
struct Covering {
    I nodes=0,leaves=0,largest=0;

    void check(Box b, const Rule& r) {
        const auto method=r.stage;
        const bool tilt=method==Stage::greatest;
        if (tilt || method==Stage::steep) {
            for (int j : {1,4,5}) {
                b[j].hi=std::min(b[j].hi,b[2].hi);
                b[2].lo=std::max(b[2].lo,b[j].lo);
                if (b[j].lo>b[j].hi || b[2].lo>b[2].hi) return;
            }
        }
        ++nodes;
        Split split(b,{3,10,14,4,7,6});
        I value;
        if (tilt) {
            split=Split(b,{3,10,17,8,0,0});
            const Marker m(b[0],b[1]);
            const Slab second(m,unit(b[3],r.quadrant),b[2]);
            const auto mesh=levels(split.size);
            value=markedSlab(m,second,projection(b[2].hi),b[2].hi<=yawPitch,
                             split.size<300000,{mesh.low,mesh.mid,mesh.tail},goal,m.corner());
        } else if (method==Stage::crossedMarks) {
            split=Split(b,{3,7,3,7,0,0});
            value=crossedArc(Marker(b[0],b[1]),Marker(b[2],b[3],true),
                             split.size<250000,levels(split.size));
        } else {
            if (method==Stage::steep) split=Split(b,{3,9,13,6,4,4});
            if (method==Stage::opposite) split=Split(b,{3,12,19,4,16,0});
            value=layers(b,r,split.size);
        }
        if (value<goal) {
            ++leaves;
            largest=std::max(largest,value);
            return;
        }
        const int j=split.axis;
        if (split.size<2000 || j<0 || b[j].size()<2) {
            std::cerr<<"Unresolved: chart "<<r.chart<<", mode "<<int(method)
                     <<", direction "<<r.quadrant<<" side "<<r.side
                     <<" sign "<<r.sign<<" factor "<<r.job.factor<<" value "<<value
                     <<" after "<<nodes<<" boxes ";
            for (auto x:b) std::cerr<<'['<<x.lo<<','<<x.hi<<"] ";
            std::cerr<<'\n';
            throw std::runtime_error("unfinished cover");
        }
        const auto x=b[j];
        const I mid=alternate ? x.hi-x.size()/2 : x.mid();
        b[j].hi=mid;
        check(b,r);
        b[j]={mid,x.hi};
        check(b,r);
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
        proof.check(Box{{{-narrowRatio,narrowRatio},{0,lowPitch},{-turn,turn},{0,lowPitch},{},{}}},r);
        proof.report("cross");
    }
    if (part==2) {
        r.stage=Stage::opposite;
        r.job={S,S,adverse,0,0,true,true,lowPitch};
        for (int j=0;j<4;++j) for (int side : {-1,1}) for (int sign : {-1,1}) {
            r.quadrant=r.chart=j;
            r.side=side;
            r.sign=sign;
            proof.check(Box{{{0,S},{0,lowPitch},{0,lowPitch},point(S),{0,lowPitch},{}}},r);
        }
        proof.report("opposite");
    }
}

void sectionCover(int idx, bool steep) {
    Covering proof;
    const auto job=tests[idx];
    Rule r{steep ? Stage::steep : Stage::sections,job};
    const Interval range{0,r.narrow() ? narrowRatio : S};
    const I p=job.pivot;
    if (p<=0 || p>lowPitch) throw std::logic_error("pitch split");
    for (int side : {1,-1}) {
        if (side<0 && job.wide && !job.extra) continue;
        r.side=side;
        for (int j=0;j<4;++j) {
            r.quadrant=j;
            if (steep) {
                // Undirected required rays need just two quarter turns.
                for (int c=0;c<2;++c) {
                    r.chart=c;
                    proof.check(Box{{range,{0,lowPitch},{p,lowPitch},{-S,S},
                                      {0,job.extra ? lowPitch : 0},{0,lowPitch}}},r);
                }
            } else {
                r.chart=j;
                proof.check(Box{{range,{0,p},{0,p},r.firstSlope(),
                                  {0,job.extra ? p : 0},{0,job.diagonal ? p : 0}}},r);
            }
        }
    }
    proof.report((steep ? "steep-" : "case-")+std::to_string(idx+1));
}

constexpr int jobs=static_cast<int>(sizeof(tests)/sizeof(Case));
constexpr int total=3+2*jobs;
void certificate(int which) {
    for (int n=0;n<total;++n) {
        if (which>=0 && n!=which) continue;
        if (n<3) initial(n);
        else sectionCover((n-3)%jobs,n>=jobs+3);
    }
    if (which<0) std::cout<<"All caps below 219/100."<<std::endl;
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
                const std::string value=argv[++i];
                if (value.empty() || value.find_first_not_of("0123456789")!=std::string::npos) return 2;
                which=std::stoi(value);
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
