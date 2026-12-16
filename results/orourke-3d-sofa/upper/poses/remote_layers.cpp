// A section bound at the two distant turns. All decimal input is integral
// in units of 10^-6. See REMOTE_LAYERS.md for the geometry and the cover.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace remote {
using I = std::int64_t;
using W = __int128_t;
constexpr I S = 1000000, C = 1414214;
constexpr int maxLines = 48;
bool alternate=false;

I up(I a, I b) { return a/b + (a%b > 0); }
I down(I a, I b) { return a/b - (a%b < 0); }
I mulUp(I a, I b) { return up(a*b,S); }
I mulDown(I a, I b) { return down(a*b,S); }
I root(I a) {
    if (a<0) throw std::logic_error("negative radicand");
    I r = static_cast<I>(std::sqrt(static_cast<double>(a)));
    while ((r+1)*(r+1)<=a) ++r;
    while (r*r>a) --r;
    return r;
}
I projection(I p) { return root(S*S-p*p); }

struct Interval {
    I lo, hi;
    I size() const { return hi-lo; }
    I mid() const { return lo+(hi-lo)/2; }
    I mag() const { return std::max(std::abs(lo),std::abs(hi)); }
    I near() const { return std::max<I>({0,lo,-hi}); }
};
Interval point(I x) { return {x,x}; }
Interval operator-(Interval x) { return {-x.hi,-x.lo}; }
Interval operator+(Interval x, Interval y) { return {x.lo+y.lo,x.hi+y.hi}; }
Interval operator-(Interval x, Interval y) { return x+(-y); }
Interval operator*(Interval x, Interval y) {
    auto [a,b] = std::minmax({x.lo*y.lo,x.lo*y.hi,x.hi*y.lo,x.hi*y.hi});
    return {down(a,S),up(b,S)};
}
Interval projection(Interval p) {
    return {projection(p.mag()),std::min(S,projection(p.near())+1)};
}
Interval reciprocal(Interval a) {
    if (a.lo<=0) throw std::logic_error("nonpositive denominator");
    return {S*S/a.hi,up(S*S,a.lo)};
}

struct Vec { Interval x,y; };
Vec operator+(Vec a, Vec b) { return {a.x+b.x,a.y+b.y}; }
Vec operator-(Vec a) { return {-a.x,-a.y}; }
Vec operator-(Vec a, Vec b) { return a+(-b); }
Vec operator*(Interval a, Vec v) { return {a*v.x,a*v.y}; }
Vec perp(Vec v) { return {-v.y,v.x}; }

// A signed ratio in [-1,1], followed by a multiple of a quarter turn.
Vec unit(Interval r, int quadrant=0) {
    const auto cosine = [](I x) {
        return S*S/(root(S*S+x*x)+1);
    };
    const auto sine = [](I x) {
        const I den = root(S*S+x*x);
        return Interval{down(S*x,den+(x>0)),up(S*x,den+(x<0))};
    };
    Vec a{{cosine(r.mag()),up(S*S,root(S*S+r.near()*r.near()))},
          {sine(r.lo).lo,sine(r.hi).hi}};
    while (quadrant-->0) a=perp(a);
    return a;
}

struct Line { I x,y,c; };
struct Point { I x,y,d; };
struct Edge { Point p; int incoming; };
bool inside(Point p, Line a) {
    return W(a.x)*p.x+W(a.y)*p.y<=W(a.c)*p.d;
}
Point intersection(Line a, Line b) {
    I d=a.x*b.y-b.x*a.y, x=a.c*b.y-a.y*b.c, y=a.x*b.c-b.x*a.c;
    if (!d) throw std::logic_error("parallel crossing");
    return d<0 ? Point{-x,-y,-d} : Point{x,y,d};
}

// Clip [-1,1]^2 in the doubled coordinates 2z. The supporting lines
// stay integral. The area includes a factor 1/4 to recover the unit square.
struct Polygon {
    Line lines[maxLines]{{-1,0,1},{0,-1,1},{1,0,1},{0,1,1}};
    int count=4;
    void cut(I a, I b, I c) {
        if (c>=std::abs(a)+std::abs(b)) return;
        if (count>=maxLines || std::max({std::abs(a),std::abs(b),std::abs(c)})>16*S)
            throw std::logic_error("cut out of range");
        lines[count++]={a,b,c};
    }
    // Independent area calculation for the second cover. For each
    // supporting line walk in direction (-y,x), retaining the largest
    // lower and smallest upper bound on its parameter. Sum oriented
    // triangle areas once per edge, even when zero is outside the polygon.
    I edgeArea() const {
        I sum=0;
        for (int i=0;i<count;++i) {
            const auto u=lines[i];
            if (!(u.x || u.y)) {
                if (u.c<0) return 0;
                continue;
            }
            int lo=-1,hi=-1;
            Point l{},h{};
            bool skip=false;
            for (int j=0;j<count;++j) {
                if (i==j) continue;
                const auto v=lines[j];
                const I det=u.x*v.y-u.y*v.x;
                if (det>0) {
                    if (hi<0 || !inside(h,v)) {
                        hi=j;
                        h=intersection(u,v);
                    }
                } else if (det<0) {
                    if (lo<0 || !inside(l,v)) {
                        lo=j;
                        l=intersection(u,v);
                    }
                } else {
                    const I dot=u.x*v.x+u.y*v.y;
                    const W gap=W(v.c)*(u.x*u.x+u.y*u.y)-W(u.c)*dot;
                    if (gap<0 || (gap==0 && dot>0 && j<i)) {
                        skip=true;
                        break;
                    }
                }
            }
            if (skip) continue;
            if (lo<0 || hi<0) throw std::logic_error("unbounded edge");
            if (!inside(l,lines[hi])) continue;
            const W numerator=S*(W(l.x)*h.y-W(l.y)*h.x);
            const W denominator=8*W(l.d)*h.d;
            sum+=static_cast<I>(numerator/denominator+(numerator%denominator>0));
        }
        if (sum<0) throw std::logic_error("negative edge sum");
        return std::min(S,sum);
    }
    I area() const {
        if (count==4) return S;
        if (alternate) return edgeArea();
        Edge first[maxLines+2]{{{-1,-1,1},0},{{1,-1,1},1},
                               {{1,1,1},2},{{-1,1,1},3}};
        Edge second[maxLines+2];
        Edge* a=first;
        Edge* b=second;
        int n=4;
        for (int j=4;j<count;++j) {
            const Line line=lines[j];
            bool before=inside(a[n-1].p,line);
            int m=0;
            for (int i=0;i<n;++i) {
                const auto e=a[i];
                bool after=inside(e.p,line);
                if (before!=after) {
                    b[m++]={intersection(lines[e.incoming],line),before?e.incoming:j};
                }
                if (after) b[m++]=e;
                before=after;
            }
            if (m<3) return 0;
            if (m>n+1) throw std::logic_error("nonconvex clipping order");
            std::swap(a,b);
            n=m;
        }
        I sum=0;
        Point prev=a[n-1].p;
        for (int j=0;j<n;++j) {
            const auto next=a[j].p;
            const W num=S*(W(prev.x)*next.y-W(prev.y)*next.x);
            const W den=8*W(prev.d)*next.d;
            sum+=static_cast<I>(num/den+(num%den>0));
            prev=next;
        }
        if (sum<0) throw std::logic_error("negative area");
        return std::min(S,sum);
    }
};

// The two nearby certificates use the original interpolation bound
// and split the integration at the threshold. The distant certificate
// also pairs levels across it. Keep both choices reproducible.
#if !defined(REMOTE_LAYERS_LIBRARY) || defined(REMOTE_NEARBY)
constexpr bool crossLevels=false;
#else
constexpr bool crossLevels=true;
#endif

// If x,y <= L and sqrt(x)+sqrt(y) <= 2 sqrt(M), the largest
// mean is at an extreme pair. L/2 also covers a missing slice.
I pairCap(I L,I M) {
    if (!crossLevels) return M+up((L-M)*(L-M),2*L);
    if (4*M<=L) return up(L,2);
    return L+2*M-2*root(L*M);
}

struct Width { I l,r; };
struct Layer {
    I a,b;
    Polygon left, middle;
    bool paired=false;
    void cut(Vec v, Width w, bool symmetric=true) {
        const I x=v.x.mid(), y=v.y.mid();
        const I err=v.x.hi-x+v.y.hi-y;
        const I l=w.l+err, m=up(w.l+w.r,2)+err;
        if (w.l<w.r) throw std::logic_error("increasing bound");
        left.cut(x,y,l);
        middle.cut(x,y,m);
        if (symmetric) {
            left.cut(-x,-y,l);
            middle.cut(-x,-y,m);
        }
    }
    void strip(Vec v, I l, I r) { cut(v,{l,r}); }
    I integral() const {
        const I L=left.area();
        if (!L) return 0;
        const I M=std::min(L,middle.area());
        // The square root of area is concave on nonempty slices of the
        // polytope interpolating the two endpoint lists of inequalities.
        const I cap=pairCap(L,M);
        return (b-a)*cap;
    }
};

// c + kappa t / 4 (1/sqrt((kt/2)^2 - 1) - 3), doubled-coordinate
// right hand side. Use this only for kt >= 2.11, on the decreasing part.
I spanWidth(I t, I k, I kap) {
    const I u=mulDown(t,k);
    if (u<2110000) throw std::logic_error("span range");
    const I den=root(u*u-4*S*S);
    const I factor=up(2*S*S,den)-3*S;
    if (factor>=0) throw std::logic_error("sign of span correction");
    return std::max<I>(0,C+up(mulUp(mulDown(kap,t),factor),4));
}

struct Marker {
    Vec h,v;
    Interval p,kap,inv;
    I limit;
    Marker(Interval ratio, Interval pitch, bool swapAxes=false) :
        h(unit(ratio)), v(perp(h)), p(pitch), kap(projection(p)), inv(reciprocal(kap)),
        limit(up(C*S,kap.lo)) {
        if (swapAxes) {
            std::swap(h.x,h.y);
            v=perp(h);
        }
    }
    I corner() const {
        return std::min(3*C/2,C+up(h.x.mag()+h.y.mag(),2));
    }
    void span(Layer& L, I k) const {
        L.strip(h,spanWidth(L.a,k,kap.lo),spanWidth(L.b,k,kap.lo));
    }
};

struct Slab {
    Vec normal;
    Interval gradient;
    I base;
    // The constraint is |normal.z| <= base/2 + gradient*(f-kappa*t),
    // in doubled square coordinates. At low levels f <= d + eta(z),
    // and at high levels f <= sqrt(2) - |h.z|.
    Slab(const Marker& m) : normal(m.v),gradient(m.p),base(m.kap.hi){}
    Slab(const Marker& m, Vec n, Interval q)
        : normal(projection(q)*n+(q*m.p*m.inv)*m.v),gradient(q*m.inv),base(S){}
    void add(Layer& L, const Marker& m, bool high, bool tightLow=false, I d=3*C/2) const {
        if (L.paired) {
            const Vec g=gradient*m.h;
            L.cut(normal-g,{base,base},false);
            L.cut(-normal-g,{base,base},false);
            return;
        }
        const I radius=high ? C : d+up(m.h.x.mag()+m.h.y.mag(),2);
        auto width=[&](I t) {
            // Keep the pitch dependence by factoring the difference.
            const I delta=radius-mulDown(m.kap.lo,t);
            return base+2*mulUp(delta,delta>=0 ? gradient.hi : gradient.lo);
        };
        const Width w{width(L.a),width(L.b)};
        if (high) {
            const Vec g=gradient*m.h;
            L.cut(normal+g,w);
            L.cut(normal-g,w);
        } else if (tightLow) {
            const Vec g=gradient*m.h;
            for (int sx : {1,-1}) for (int sy : {1,-1})
                L.cut(normal+Vec{sx==1 ? g.x : -g.x,sy==1 ? g.y : -g.y},w);
        } else L.cut(normal,w);
    }
};

// Pair levels on either side of the rounded one-window threshold.
// Only the low bound on the lower member and the high bound on
// the upper member are needed for the mixed half-differences.
template<class Clip>
I pairedBand(I center, I length, int count, Clip clip) {
    if (length<0 || length>center) throw std::logic_error("level pairing");
    Layer pair{center,center,{},{},true};
    clip(pair,false,false);
    const I common=pair.left.area();
    I sum=0;
    for (int j=0;j<count;++j) {
        const I a=length*j/count,b=length*(j+1)/count;
        Layer l{center-b,center-a,{},{}},r{center+a,center+b,{},{}};
        clip(l,false,false);
        clip(r,true,false);
        const I h=l.left.area();
        sum+=std::min(l.integral()+r.integral(),2*(b-a)*pairCap(h,std::min(h,common)));
    }
    return sum;
}

struct Cuts {
    int low=4, mid=6, top=18;
    template<class Bound>
    I integral(I end, I startHigh, I startSpan, Bound bound, I stop, bool paired=false) const {
        I value=0;
        const I t1=std::min(startHigh,end), t2=std::max(t1,std::min(startSpan,end));
        auto range=[&](I a, I b, int n, bool high, bool span) {
            if (a>=b) return;
            for (int i=0;i<n;++i) {
                Layer L{a+(b-a)*i/n,a+(b-a)*(i+1)/n,{},{}};
                if (L.b==L.a) continue;
                bound(L,high,span);
                value+=L.integral();
                if (value>=stop) break;
            }
        };
        if (paired) {
            const I length=std::min<I>(t2-t1,700000);
            range(0,t1-length,low,false,false);
            if (value<stop) value+=pairedBand(t1,length,mid,bound);
            if (value<stop) range(t1+length,t2,mid,true,false);
        } else {
            range(0,t1,low,false,false);
            if (value<stop) range(t1,t2,mid,true,false);
        }
        if (value<stop) range(t2,end,top,true,true);
        return value;
    }
};

I markedSlab(const Marker& m, const Slab& second, I k, bool invert, bool tightLow,
             const Cuts& mesh, I target, I d=3*C/2) {
    const Slab own(m);
    const I end=2*m.limit;
    const I start=invert ? up(2110000*S,k) : end;
    return mesh.integral(end,m.limit,start,[&](Layer& L,bool high,bool inv) {
        if (inv) m.span(L,k);
        own.add(L,m,high,tightLow,d);
        second.add(L,m,high,tightLow,d);
    },target,crossLevels);
}

I crossed(const Marker& a, const Marker& b, I k, bool tight, const Cuts& mesh, I stop) {
    const I from=std::max(a.limit,b.limit);
    return mesh.integral(2*std::min(a.limit,b.limit),from,up(2110000*S,k),
        [&](Layer& L,bool high,bool inv) {
            if (inv) {
                a.span(L,k);
                b.span(L,k);
            }
            Slab(a).add(L,a,high,tight);
            Slab(b).add(L,b,high,tight);
            if (high) {
                const Vec diff=a.inv*a.h-b.inv*b.h;
                const I m=mulUp(C,a.inv.hi+b.inv.hi);
                L.strip(diff,m-L.a,m-L.b);
            }
        },stop,crossLevels);
}

// Keep the absolute span a=d+h.v and the signed offset b in one extra
// slab |normal.v - b + q/kap t| <= 1/2, on the original material square.
void absoluteCuts(Layer& L, bool high, bool inv, const Marker& m, const Slab& s,
                  Interval d, Interval b, I k) {
    auto lower=[&](I t) {
        return 2*d.hi-mulDown(m.kap.lo,t);
    };
    L.cut(-m.h,{lower(L.a),lower(L.b)},false);
    if (inv) {
        auto upper=[&](I t) {
            const I u=mulDown(t,k);
            const I den=root(u*u-4*S*S);
            const I factor=std::max<I>(0,up(2*S*S,den)-S);
            return 2*(C-d.lo)+up(mulUp(mulUp(m.kap.hi,t),factor),2);
        };
        L.cut(m.h,{upper(L.a),upper(L.b)},false);
    }
    for (int side : {-1,1}) {
        if (side==1 && !high) continue;
        const I h0=(side==1 ? 2*C-d.lo : d.hi);
        auto width=[&](I t) {
            const I delta=h0-mulDown(m.kap.lo,t);
            return s.base+2*mulUp(delta,delta>=0 ? s.gradient.hi : s.gradient.lo);
        };
        const I l=width(L.a), r=width(L.b);
        const Vec g=(side==1 ? s.gradient : -s.gradient)*m.h;
        L.cut(g+s.normal,{l+2*b.hi,r+2*b.hi},false);
        L.cut(g-s.normal,{l-2*b.lo,r-2*b.lo},false);
    }
}

I absolute(const Marker& m, const Slab& s, Interval d, Interval b,
           I k, const Cuts& mesh, I stop) {
    return mesh.integral(2*m.limit,m.limit,up(2110000*S,k),
        [&](Layer& L,bool high,bool inv) {
            absoluteCuts(L,high,inv,m,s,d,b,k);
        },stop);
}

constexpr I trial=2300000;
constexpr I target=trial*S;
constexpr I maxPitch=435000;
constexpr I yawPitch=300000;
constexpr I pitch=150000;
constexpr I ratio=970000;
static_assert(maxPitch*trial>S*S && C*C>2*S*S);
static_assert(11*yawPitch*yawPitch<S*S);
static_assert((S*S-ratio*ratio)*W(S*S-pitch*pitch)>
              (S*S+ratio*ratio)*W(pitch*pitch));

using Box=std::array<Interval,6>;
enum class Test { maximumPitch, sector, pair };
struct Split {
    int axis=-1;
    I size=0;
    Split(const Box& b, std::array<I,6> weights) {
        for (int j=0;j<6;++j) {
            I next=weights[j]*b[j].size();
            if (next>size) { axis=j; size=next; }
        }
    }
};
struct Cover {
    Test test;
    I nodes=0, leaves=0, offsets=0, largest=0;
    I k=projection(pitch);
    Cuts mesh(I size) const {
        if (alternate) {
            if (size>480000) return {3,6,10};
            if (size>78000) return {4,8,15};
            return {7,16,29};
        }
        if (size>500000) return {2,5,8};
        if (size>85000) return {3,8,14};
        return {6,14,26};
    }
    void run(Box b, int quadrant=0, bool center=true) {
        if (test==Test::maximumPitch) {
            // p cannot exceed the maximum q.
            b[1].hi=std::min(b[1].hi,b[2].hi);
            b[2].lo=std::max(b[1].lo,b[2].lo);
            if (b[1].lo>b[1].hi || b[2].lo>b[2].hi) return;
        }
        if (test==Test::pair && b[0].lo>b[2].hi) return;
        ++nodes;
        const auto [r,p,q,s,d,bias]=b;
        Marker m(r,p);
        I value=target;
        Split split(b,{5,9,17,4,0,0});
        if (test==Test::maximumPitch) {
            split=Split(b,{3,10,17,8,0,0});
            Slab second(m,unit(s,quadrant),q);
            value=markedSlab(m,second,projection(q.hi),q.hi<=yawPitch,
                             split.size<150000,mesh(split.size),target);
        } else if (test==Test::pair) {
            // For this test the last two live coordinates q,s are the
            // second signed slope and the second pitch magnitude.
            split=Split(b,{3,7,3,7,0,0});
            Marker second(q,s,true);
            value=crossed(m,second,k,split.size<250000,mesh(split.size),target);
        } else {
            Slab second(m,unit(s,quadrant),q);
            if (center) {
                value=markedSlab(m,second,k,true,split.size<260000,
                                 mesh(split.size),target,d.hi);
            }
            if (value>=target && split.size<100000) {
                ++offsets;
                split=Split(b,{3,1,6,3,4,3});
                const Cuts fine=split.size>130000 ? Cuts{3,4,9} :
                    split.size>35000 ? Cuts{4,7,14} : Cuts{6,14,25};
                value=absolute(m,second,d,bias,k,alternate ? mesh(split.size) : fine,target);
            }
        }
        if (value<target) {
            ++leaves;
            largest=std::max(largest,value);
            return;
        }
        const int axis=split.axis;
        if (split.size<1000 || axis<0 || b[axis].size()<2) {
            for (auto x:b) std::cerr<<'['<<x.lo<<','<<x.hi<<"] ";
            std::cerr<<"quadrant "<<quadrant<<'\n';
            throw std::runtime_error("unresolved parameter box");
        }
        const Interval x=b[axis];
        const I mid=x.mid();
        b[axis].hi=mid;
        run(b,quadrant,axis<4 || (axis==4 && x.size()>=50000));
        b[axis]={mid,x.hi};
        run(b,quadrant,axis<4);
    }
    void summary(const char* name) const {
        if (!leaves || largest>=target) throw std::runtime_error("incomplete cover");
        std::cout<<name<<" nodes "<<nodes<<" leaves "<<leaves<<" absolute "<<offsets
                 <<" largest "<<largest<<"/"<<S*S<<std::endl;
    }
};
void certificate() {
    // Each pair of adjacent parameter intervals shares its boundary.
    const I pivot=alternate ? 225000 : 200000;
    for (Interval q : {Interval{yawPitch,maxPitch},Interval{pivot,yawPitch},Interval{pitch,pivot}}) {
        Cover c{Test::maximumPitch};
        for (int j=0;j<4;++j) c.run(Box{{{0,S},{0,q.hi},q,{-S,S},{}, {}}},j);
        c.summary("maximum pitch");
    }
    Cover angles{Test::sector};
    for (int j=0;j<4;++j)
        for (Interval a : {Interval{ratio,S},Interval{-S,-ratio}})
            angles.run(Box{{{0,S},{0,pitch},{0,pitch},a,{S,3*C/2},{-2*S,2*S}}},j);
    angles.summary("near bisector");
    Cover pair{Test::pair};
    pair.run(Box{{{-ratio,ratio},{0,pitch},{-ratio,ratio},{0,pitch},{}, {}}});
    pair.summary("crossed diagonals");
}
} // namespace remote

#ifndef REMOTE_LAYERS_LIBRARY
int main(int argc, char** argv) {
    if (argc==2 && std::string(argv[1])=="--alternate") remote::alternate=true;
    else if (argc!=1) return 2;
    try {
        remote::certificate();
        std::cout<<"All caps below 23/10.\n";
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
#endif
