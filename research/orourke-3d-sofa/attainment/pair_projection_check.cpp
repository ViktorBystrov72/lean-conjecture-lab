// Certificate for PAIR_PROJECTION.md. All tests are inclusive.
#include "gate_bounds.hpp"

namespace {
constexpr Range zero{0,0}, half{D/2,D/2}, unit{0,D};
constexpr Int capPitch=519*D/1000+1;

struct Vec {
    Range x, y, u;
    Vec operator-() const { return {-x,-y,-u}; }
    Range eval(Range X, Range Y, Range U) const { return x*X+y*Y+u*U; }
};

std::array<Range,2> sin_cos(Range t) {
    const auto lo = circle(t.lo), hi = circle(t.hi);
    return {Range{lo[1],min(D,hi[1]+1)}, Range{hi[0],min(D,lo[0]+1)}};
}

bool intersect(Range &a, Range b) {
    a.lo=max(a.lo,b.lo);
    a.hi=min(a.hi,b.hi);
    return !a.empty();
}

bool restrict_var(Range &x, Range m, Range y) {
    if (m.hi<0) return restrict_var(x,-m,-y);
    if (m.lo>0)
        return intersect(x,{div_lo(y.lo,y.lo>0 ? m.hi:m.lo),
                            div_hi(y.hi,y.hi>0 ? m.lo:m.hi)});
    const auto r=m*x;
    return r.lo<=y.hi && y.lo<=r.hi;
}

// Upper bounds on the mean height of a convex region. Each upper and
// lower plane applies everywhere on the rectangle, independently of
// which one is chosen on the individual cells.
struct Piece {
    std::array<Plane,8> bottom,top;
    int nb=0,nt=0;
    void cap(Vec m, Int k) {
        constexpr Int tiny=D/512;
        if (m.y.mid()>=0) {
            const Int a=max(tiny,m.y.lo);
            const Int cost=max<Int>(0,m.y.hi-a)+mul_hi(height,a-m.y.lo);
            top[nt++]=(Plane{k+cost,-m.x.lo,-m.u.lo}).upper(a);
        } else {
            const Int a=max(tiny,-m.y.lo);
            bottom[nb++]=(Plane{-k-a-m.y.hi,m.x.lo,m.u.lo}).lower(a);
        }
    }
    void base(Int l) {
        bottom[nb++]={l,0,0};
        top[nt++]={height,0,0};
    }
    static Plane rescale(Plane a, Int x, Int u, Int dx, Int du) {
        return {a.c+mul_hi(a.x,x)+mul_hi(a.u,u),mul_hi(a.x,dx),mul_hi(a.u,du)};
    }
    void narrow(Int x, Int u, Int dx, Int du) {
        for(int i=0;i<nt;++i) top[i]=rescale(top[i],x,u,dx,du);
        for(int i=0;i<nb;++i) bottom[i]=-rescale(-bottom[i],x,u,dx,du);
    }
    Int bound(Int n, Int stop) const {
        const Int scale=8*n*n*n;
        Int sum=0;
        for (int i=0;i<n;++i) {
            for (int j=0;j<n;++j) {
                auto at=[=](Plane a) {
                    return Local{2*n*a.c+(2*i+1)*a.x+(2*j+1)*a.u,a.x,a.u};
                };
                Local l=at(bottom[0]), h=at(top[0]);
                for (int k=1;k<nb;++k) l=larger(l,at(bottom[k]));
                for (int k=1;k<nt;++k) h=smaller(h,at(top[k]));
                sum+=part(h,l);
            }
            if(sum>stop*scale) return stop+1;
        }
        return up(sum,scale);
    }
};

struct Box {
    // Four circle parameters, w, lower h offset and lower g threshold.
    std::array<Range,7> r;
    bool neg_a,neg_p,neg_t,neg_d;
};

bool short_roof(Vec m, Int k) {
    const Int y=m.y.lo;
    if(y<=0)return false;
    const Int base=2*k-m.x.lo-m.u.lo;
    const Int rad=m.x.square().hi+m.u.square().hi;
    constexpr int rows[][2]={
        {2092,165},{2091,175},{2090,180},{2087,200},{2084,220},
        {2080,250},{2078,270},{2072,300},{2068,320},{2064,350},
        {2050,425},{2025,540},{2003,650}
    };
    for(auto &r:rows) {
        if(base*500>y*(r[0]-1000)) return false;
        const Int a=y*r[1]/1000;
        if(rad*D<=a*a)return true;
    }
    return false;
}

struct Geometry {
    Vec f,g,h,F;
    Range a,b,s,c,p,t,d,k,L,K,sw,ell,beta,kw;
    bool possible(Box &box) {
        auto &r=box.r;
        if(box.neg_a && box.neg_d)return false;
        if(box.neg_a) {
            r[0].hi=min(r[0].hi,r[3].hi);
            r[3].lo=max(r[0].lo,r[3].lo);
        }
        if(box.neg_d) {
            r[3].hi=min(r[0].hi,r[3].hi);
            r[0].lo=max(r[0].lo,r[3].lo);
        }
        if(r[0].empty()||r[3].empty())return false;
        auto aa=sin_cos(r[0]),ss=sin_cos(r[1]),tt=sin_cos(r[2]),dd=sin_cos(r[3]);
        a=box.neg_a?-aa[0]:aa[0]; b=aa[1];
        s=ss[0]; c=ss[1];
        t=box.neg_t?-tt[0]:tt[0]; p=box.neg_p?-tt[1]:tt[1];
        d=box.neg_d?-dd[0]:dd[0]; k=dd[1];
        K=a*k+d*b; L=b*k-a*d;
        if(!intersect(K,unit)||!intersect(L,{-D,D}))return false;
        f={-a,b*c,b*s};
        F={-d,-(k*c),-(k*s)};
        g={b*p,a*p*c-t*s,a*p*s+t*c};
        h={b*t,a*t*c+p*s,a*t*s-p*c};
        if(!intersect(g.y,{-D,D})||!intersect(g.u,{-D,D})||
           !intersect(h.y,{-capPitch,capPitch})||!intersect(h.u,{-D,D}))return false;
        if(min(f.y.lo,g.y.lo)>capPitch)return false;
        Range &w=r[4], &z=r[5], &v=r[6];
        // Pairing with the displacement, and the three outer maxima.
        auto gap=f.x-f.y;
        if((gap+f.u*(half-w)).lo>0)return false;
        if(f.u.hi>0 && (gap.lo>=0 || f.u.lo>0))
            w.lo=max(w.lo,D/2+div_lo(gap.lo,gap.lo>=0?f.u.hi:f.u.lo));
        const Int cost=max<Int>(0,f.x.hi)+mul_hi(height,f.y.hi);
        if(cost<D) {
            if(!f.u.hi)return false;
            w.hi=min(w.hi,D-div_lo(D-cost,f.u.hi));
        }
        const Int need=D-max<Int>(0,F.x.hi)+F.y.lo;
        if(need>0) {
            if(!F.u.lo)return false;
            w.lo=max(w.lo,div_lo(need,-F.u.lo));
        }
        v.hi=min(v.hi,g.eval(unit,{-D,height},unit).hi-D);
        if(g.u.lo>0)w.hi=min(w.hi,div_hi(v.hi,g.u.lo));
        if(w.empty())return false;
        v.lo=max(v.lo,(g.u*w).lo);
        if(v.empty())return false;
        sw=f.u*w; kw=F.u*w;
        if(short_roof(f,D+sw.hi)||short_roof(g,D+v.hi))return false;

        auto witness=[&](Range X,Range Y,Range U){
            auto hv=h.eval(X,Y,U),gv=g.eval(X,Y,U),fv=f.eval(X,Y,U);
            if(!intersect(z,{-hv.hi,D-hv.lo}))return false;
            v.lo=max(v.lo,gv.lo-D);
            if(fv.hi<sw.lo)v.hi=min(v.hi,gv.hi);
            return !v.empty()&&fv.lo<=D+sw.hi&&F.eval(X,Y,U).lo<=D+kw.hi;
        };
        if(!witness(zero,zero,w)||!witness(one,zero,unit)||
           !witness(unit,-one,unit)||!witness(unit,{12*D/10,height},unit)||
           !witness(unit,{-D,height},one)||!witness(unit,{-D,height},zero))return false;
        if(short_roof(h,D-z.lo)||short_roof(-h,z.hi))return false;

        // On F = 1, g is compulsory. On f = 1, only the upper
        // bound on g applies. The displayed levels are relative to b.
        auto face=[&](bool neg){
            Range X=unit,U=unit;
            const Range m=neg?-F.y:f.y;
            const Range j=neg?d:a, coeff=neg?-F.u:f.u;
            const Range sg=neg?-one:one;
            for(int i=0;i<2;i++) {
                Range rhs=sg*(one+j*X)-coeff*(U-w);
                const Range Y=m*Range{-D,height};
                if(!intersect(rhs,Y))return false;
                if(!restrict_var(X,sg*j,Y+coeff*(U-w)-sg))return false;
                if(!restrict_var(U,coeff,sg*(one+j*X)-Y+coeff*w))return false;
            }
            const Range u=U-w;
            const Range r0=neg?(L*X-a):(X+a);
            const Range m0=neg?k:b;
            // r0=m0*r, v0=m0*c*T.
            const Range v0=m0*u-sg*s*(one+j*X);
            Range gg=p*c*r0+t*v0+m*g.u*w;
            Range hh=t*c*r0-p*v0+m*h.u*w;
            if(!intersect(gg,m*Range{neg?v.lo:-6*D,D+v.hi}))return false;
            if(!intersect(hh,m*Range{-z.hi,D-z.lo}))return false;
            if(m.lo>0) {
                const Range gz=gg.over(m), hz=hh.over(m);
                if(!intersect(z,{-hz.hi,D-hz.lo}))return false;
                v.lo=max(v.lo,gz.lo-D);
                if(neg)v.hi=min(v.hi,gz.hi);
            }
            return !v.empty();
        };
        if(!face(true)||!face(false))return false;
        // f_y*g - g_y*f = -h_u*X + h_x*U.
        auto cross=f.y*(one+v)-g.y*(one+sw)+h.u*unit-h.x*unit;
        if(cross.hi<0||(g.y.lo>=0 && cross.lo>0))return false;
        Range hc{-z.hi,D-z.lo};
        if(!restrict_var(hc,g.y,h.y*(one+v)-f.u*unit+f.x*unit)||
           !intersect(z,{-hc.hi,D-hc.lo}))return false;
        ell=v;beta=z;
        return true;
    }

    Piece whole()const {
        Piece q;
        q.base(-D);
        q.cap(f,D+sw.hi);
        q.cap(g,D+ell.hi);
        q.cap(h,D-beta.lo);
        q.cap(-h,beta.hi);
        q.cap(F,D+kw.hi);
        return q;
    }

    bool small(int n) const {
        Piece q=whole();
        if(q.bound(n,volume)<=volume)return true;
        // BOX_LOSS.md limits the part of the material below each level.
        // Use the part above it even when the gate would remove a gap.
        if(f.y.lo>D*55/100) {
            constexpr int tails[][2]={{40,1820},{100,1858},{0,1790},
                                      {150,1895},{200,1928}};
            for(auto &row:tails) {
                const Int limit=volume-up(row[1]*D,1000);
                auto tail=q;
                tail.bottom[0].c=D+row[0]*D/1000;
                if(tail.bound(n,limit)<=limit)return true;
            }
        }
        Piece neg;
        neg.base(-D);
        neg.cap(f,sw.hi);neg.cap(-g,-ell.lo);
        neg.cap(g,D+ell.hi);
        neg.cap(h,D-beta.lo);neg.cap(-h,beta.hi);
        neg.cap(F,D+kw.hi);
        const Int lim=volume-neg.bound(n,volume);
        if(lim<0)return false;
        q.cap(-f,-sw.lo);
        if(q.bound(n,lim)<=lim)return true;
        const Int sine=root(d.square().lo+F.u.square().lo);
        if(mul_lo(sine,lim)>=D)return true;
        for(int i:{20,16,24,12,19,21,8,18,22,26,14,6}) {
            const Int shift=i*D/20;
            if(shift>=lim)continue;
            const Int x=max<Int>(0,mul_lo(d.lo,shift));
            const Int u=mul_lo(-F.u.hi,shift);
            const Int dx=D-x+min<Int>(0,mul_hi(d.hi,shift)),du=D-u;
            if(dx<=0||du<=0)return true;
            const Int area=mul_hi(dx,du);
            if(!area)return true;
            const Int target=div_lo(lim-shift,area);
            if(target>=D+height)return true;
            Piece z;
            z.base(-D+mul_lo(-F.y.hi,shift));
            z.cap(f,D+sw.hi+min<Int>(0,mul_hi(L.hi,shift)));
            z.cap(-f,-sw.lo-max<Int>(0,mul_lo(L.lo,shift)));
            z.cap(g,D+ell.hi+min<Int>(0,mul_hi((K*p).hi,shift)));
            z.cap(h,D-beta.lo+min<Int>(0,mul_hi((K*t).hi,shift)));
            z.cap(-h,beta.hi-max<Int>(0,mul_lo((K*t).lo,shift)));
            z.narrow(x,u,dx,du);
            if(z.bound(n,target)<=target)return true;
        }
        return false;
    }
};

struct Cover {
    std::uint64_t boxes=0;
    int depth=0;
    void visit(Box box,int level=0) {
        ++boxes;
        depth=max(depth,level);
        Geometry g;
        if(!g.possible(box))return;
        int axis=0;
        Int longest=0;
        constexpr int weight[7]={4,4,3,2,1,1,1};
        for(int i=0;i<7;++i) {
            Int length=box.r[i].width()*weight[i];
            if(i==3&&g.f.y.lo>D*8/10)length=mul_hi(length,max(D/50,g.s.hi/4));
            if(i==4)length=mul_hi(length,max(g.f.u.hi,g.g.u.magnitude()));
            if(length>longest){longest=length;axis=i;}
        }
        int n=longest>D/3?3:longest>D/7?5:longest>D/16?7:
              longest>D/32?8:longest>D/64?10:longest>D/128?14:18;
        if(g.small(n))return;
        auto r=box.r[axis];
        if(longest<=D/1400||level>100||r.width()<=1) {
            if(g.small(3*n))return;
            std::fprintf(stderr,"Unresolved box at depth %d. Signs %d %d %d %d\n",
                         level,box.neg_a,box.neg_p,box.neg_t,box.neg_d);
            for(auto x:box.r)std::fprintf(stderr,"[%lld,%lld]/2^20\n",
                               (long long)x.lo,(long long)x.hi);
            std::abort();
        }
        box.r[axis].hi=r.mid();visit(box,level+1);
        box.r[axis]={r.mid(),r.hi};visit(box,level+1);
    }
};

constexpr int slices=16,jobs=16*slices;
Box initial(int task) {
    int i=task%slices;
    Box u{};
    u.neg_a=(task&slices)!=0;u.neg_p=(task&(slices*2))!=0;
    u.neg_t=(task&(slices*4))!=0;u.neg_d=(task&(slices*8))!=0;
    u.r.fill(unit);
    u.r[1]={i*D/slices,(i+1)*D/slices};
    if(!u.neg_d)u.r[3].hi=415*D/1000+1;
    u.r[5]={-D,2*D};
    u.r[6]={0,5*D};
    return u;
}
} // namespace

int main(int argc,char**argv) {
    int workers=argc>1?std::atoi(argv[1]):1;
    int start=argc>2?std::atoi(argv[2]):0;
    int stop=argc>3?std::atoi(argv[3]):jobs;
    if(argc>4||workers<1||workers>jobs||start<0||stop>jobs||start>=stop)return 2;
    std::atomic<int> next{start};
    std::array<Cover,jobs> result{};
    auto work=[&] {
        for(int task=next++;task<stop;task=next++) {
            auto &z=result[task];
            z.visit(initial(task));
            std::fprintf(stderr,"Part %d of %d. Boxes %llu, depth %d.\n",task+1,jobs,
                        (unsigned long long)z.boxes,z.depth);
        }
    };
    std::vector<std::thread> pool;
    for(int i=1;i<workers;++i)pool.emplace_back(work);
    work();
    for(auto &th:pool)th.join();
    std::uint64_t total=0;int depth=0;
    for(int i=start;i<stop;++i) {
        if(!result[i].boxes)return 1;
        total+=result[i].boxes;
        depth=max(depth,result[i].depth);
    }
    std::printf("Checked parts %d to %d of %d. Boxes %llu, depth %d.\n",
                start+1,stop,jobs,(unsigned long long)total,depth);
}
