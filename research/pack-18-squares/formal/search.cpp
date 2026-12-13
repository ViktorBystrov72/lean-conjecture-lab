// Untrusted search for sparse planar cuts. The only proof objects are integer
// halfplanes, their dependencies, and the angular intervals where they apply.
// Floating point arithmetic in this file does not enter the Lean verifier.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using Z = int64_t;
using W = __int128_t;
using std::vector;
constexpr Z D = 1000000000, U = 4822876000;
constexpr Z M = 100000000;
constexpr double slack=1.5e-8;
double small=1.e-10;
constexpr int digits[21][2] = {
    {359,797},{359,1203},{390,390},{390,1610},{617,617},{617,1383},{716,1000},
    {797,359},{797,1641},{1000,716},{1000,1000},{1000,1284},{1203,359},{1203,1641},
    {1284,1000},{1383,617},{1383,1383},{1610,390},{1610,1610},{1641,797},{1641,1203}};

Z floorq(W a, W b) {
    assert(b > 0);
    W r = a / b - (a < 0 && a % b != 0);
    assert(-W(INT64_MAX) <= r && r <= W(INT64_MAX));
    return Z(r);
}

struct Point { double x, y; };
struct H {
    // a*x + b*y <= k for the coordinates measured in billionths.
    Z a,b,k;
    double value(Point p) const { return a*p.x + b*p.y - double(k)/D; }
};
Z cross(H l, H r) { return l.a*r.b-l.b*r.a; }
Point vertex(H l, H r) {
    Z det = cross(l,r);
    assert(det > 0);
    return {double(W(l.k)*r.b-W(r.k)*l.b)/det/D, double(W(r.k)*l.a-W(l.k)*r.a)/det/D};
}
struct Axis {
    Z a,b,q;
    Z mark(int i) const { return (a*digits[i][0]+b*digits[i][1])*(U/2000); }
    Axis turn() const { return {-b,a,q}; }
    double value(Point p) const { return a*p.x+b*p.y; }
    H lower(Z k) const { return {-a,-b,-k}; }
};
using Axes = std::array<Axis,4>;
Axes frame(Z e,Z k) {
    Axis u{k*k-e*e,2*k*e,k*k+e*e};
    Axis v=u.turn();
    return {u,v,v.turn(),v.turn().turn()};
}
Z spread(Axis u,Axis v) {
    return std::abs(u.a*v.a+u.b*v.b)+std::abs(u.a*v.b-u.b*v.a);
}
struct Range {
    int l,r;
    int width() const { return r-l; }
};

struct Grid {
    Z K;
    vector<Axes> end;
    explicit Grid(int k): K(k) {
        assert(4<=k && k<=2048);
        for(int i=0;i<=k;i++) end.push_back(frame(i,k));
    }
    Z wall(Range h) const {
        auto bound=[](Axis n){ return D*(n.a+n.b)/(2*n.q); };
        return std::min(bound(end[h.l][0]),bound(end[h.r][0]));
    }
    Z outer(Axis u,Range h) const { return floorq(W(u.q)*D*(K+h.width()),2*K)+1; }
    Z disc(Z q,Range h,int divisor=2) const {
        return floorq(W(q)*D*(2*K*K-Z(h.width())*h.width()),divisor*2*K*K);
    }
    Z weight(int e,Range b) const {
        auto n=end[e][0];
        if(e==b.l||e==b.r) return disc(n.q,b);
        auto sup=[&](Axis v){ return floorq(W(D)*spread(n,v),2*v.q); };
        return std::min(sup(end[b.l][0]),sup(end[b.r][0]));
    }
};

enum Rule { Wall, Own, Coord, Angle, Near, Other, Pair };
struct Polygon {
    // edge[i] goes from the preceding vertex to v[i].
    vector<int> edge;
    vector<Point> v;
    int n() const { return int(edge.size()); }
    bool empty() const { return edge.empty(); }
    int next(int i) const { return i+1==n()?0:i+1; }
    double minp(Axis u) const {
        double x=1.e99;
        for(auto p:v)x=std::min(x,u.value(p));
        return x;
    }
};
struct Cell {
    int owner;
    Range band;
    Polygon p;
    int closed = -1;
};
struct Cut { int owner, code, value; };

#include "trace.inc"
struct Engine {
    Grid g;
    vector<int> labels;
    vector<Cut> cuts;
    vector<H> fact;
    vector<Cell> cells;
    std::array<vector<int>,21> leaves;
    int extra=0;
    Writer trace;
    int finalSize;
    explicit Engine(int mask,int K):g(K),finalSize(K) {
        for(int i=0;i<21;i++) if(mask>>i&1) labels.push_back(i);
    }
    H line(int i) const { return fact.at(i); }
    int add(Cell& s,H h,bool dead=false) {
        int id=int(fact.size());
        fact.push_back(h);
        if(dead) {
            s.closed=id;
            s.p={};
        }
        return id;
    }
    bool rebuild(Polygon& p) const {
        p.v.resize(p.n());
        for(int i=0;i<p.n();i++) {
            H a=line(p.edge[i]), b=line(p.edge[p.next(i)]);
            if(cross(a,b)<=0)return false;
            p.v[i]=vertex(a,b);
        }
        return true;
    }
    void init(Cell& s) {
        Z w=g.wall(s.band);
        s.p.edge.clear();
        for(auto [a,b,k]:std::array<H,4>{{{1,0,U-w},{0,1,U-w},{-1,0,-w},{0,-1,-w}}})
            s.p.edge.push_back(add(s,{a,b,k}));
        if(!rebuild(s.p))throw std::logic_error("box");

    }
    // Only a certificate generator. Badly conditioned intersections are
    // skipped, leaving a sound but potentially weaker relaxation.
    bool insert(Cell& s,Rule why,int arg,H h,int first,int last) {
        Polygon& p=s.p;
        int count=1;
        for(int i=first;i!=last;i=p.next(i))++count;
        int after=p.next(last);
        if(cross(line(p.edge[first]),h)<=0||cross(h,line(p.edge[after]))<=0)return false;
        trace.record(s,why,arg,first,count,h);
        int id=add(s,h);
        Polygon q;
        q.edge.push_back(id);
        for(int i=after;;i=p.next(i)) {
            q.edge.push_back(p.edge[i]);
            if(i==first)break;
        }
        if(!rebuild(q))throw std::logic_error("invalid cut");
        p=std::move(q);

        return true;
    }
    bool half(Cell& s,Rule why,int arg,H h) {
        auto& p=s.p;
        if(p.empty())return false;
        auto bad=[&](int j){return h.value(p.v[j])>1.e-11*(std::abs(h.a)+std::abs(h.b));};
        int good=0;
        while(good<p.n()&&bad(good))++good;
        if(good==p.n()) {
            trace.record(s,why,arg,0,0);
            add(s,h,true);
            return true;
        }
        int first=p.next(good);
        while(first!=good&&!bad(first))first=p.next(first);
        if(first==good)return false;
        int last=first;
        while(bad(p.next(last)))last=p.next(last);
        return insert(s,why,arg,h,first,last);
    }
    void basic(Cell& s,bool root) {
        if(root)init(s);
        else {
            Z w=g.wall(s.band);
            int z=0;
            for(auto h:std::array<H,4>{{{1,0,U-w},{0,1,U-w},{-1,0,-w},{0,-1,-w}}})
                half(s,Wall,z++,h);
        }
        int z=0;
        for(auto u:frame(s.band.l+s.band.r,2*g.K)) {
            half(s,Own,z++,{u.a,u.b,u.mark(s.owner)+g.outer(u,s.band)});
        }
        for(int l=0;l<int(cuts.size())&&!s.p.empty();l++) {
            auto [i,kind,k]=cuts[l];
            if(s.owner!=i)continue;
            if(kind<4) {
                Z d=(kind%2)?-1:1;
                half(s,Coord,l,H{kind<2?d:0,kind<2?0:d,d*k*(D/1000000)});
            } else if((kind==4 && s.band.l*128>k*g.K) ||
                      (kind==5 && s.band.r*128<k*g.K)) {
                trace.record(s,Angle,l,0,0);
                add(s,{},true);
            }
        }
    }

    // A forbidden open polygon is given by a disjunction of permitted
    // halfplanes. Each removed cap is justified separately in Lean.
    bool one(Cell& s,Rule why,int arg,const vector<H>& allowed) {
        Polygon& p=s.p;
        if(p.empty())return false;
        auto bad=[&](Point a) {
            for(auto h:allowed)
                if(h.value(a)<=slack*(std::abs(h.a)+std::abs(h.b)))return false;
            return true;
        };
        int good=0;
        while(good<p.n()&&bad(p.v[good]))++good;
        if(good==p.n()) {
            trace.record(s,why,arg,0,0);
            add(s,{},true);
            return true;
        }
        int first=p.next(good);
        while(first!=good&&!bad(p.v[first]))first=p.next(first);
        if(first==good)return false;
        int last=first;
        while(bad(p.v[p.next(last)]))last=p.next(last);
        auto mix=[&](Point a,Point b) {
            double best=1;
            for(auto h:allowed) {
                double m=slack*(std::abs(h.a)+std::abs(h.b));
                double u=h.value(a)-m, v=h.value(b)-m;
                if(v<=0)best=std::min(best,u/(u-v));
            }
            return Point{a.x+(b.x-a.x)*best,a.y+(b.y-a.y)*best};
        };
        auto a=mix(p.v[first],p.v[(first+p.n()-1)%p.n()]);
        auto b=mix(p.v[last],p.v[p.next(last)]);
        double m=std::max(std::abs(a.x-b.x),std::abs(a.y-b.y));
        if(m<1.e-10)return false;
        Z A=std::llround((b.y-a.y)*M/m), B=std::llround((a.x-b.x)*M/m);
        double scale=std::abs(A)+std::abs(B);
        Z K=Z(std::ceil((std::max(A*a.x+B*a.y,A*b.x+B*b.y)+scale*1.e-10)*D));
        H h{A,B,K};
        if(h.value(p.v[first])<scale*1.e-10||h.value(p.v[last])<scale*1.e-10)return false;
        bool strong=false;
        for(int i=first;;i=p.next(i)) {
            if(h.value(p.v[i])>scale*small){strong=true;break;}
            if(i==last)break;
        }
        if(!strong)return false;
        return insert(s,why,arg,h,first,last);
    }
    void any(Cell& s,Rule why,int arg,const vector<H>& allowed) {
        for(int times=0;times<6;times++)if(!one(s,why,arg,allowed))return;
        ++extra;
    }
    void local(Cell& s) {
        vector<H> allow;
        int i=s.owner;
        for(int j=0;j<21&&!s.p.empty();j++)if(i!=j) {
            int dx=digits[i][0]-digits[j][0],dy=digits[i][1]-digits[j][1];
            if(dx*dx+dy*dy>350000)continue;
            for(int z=0;z<4&&!s.p.empty();z++) {
                allow.clear();
                for(int e:{s.band.l,s.band.r}) {
                    auto b=g.end[e][z];
                    for(auto a:g.end[e]) allow.push_back({b.a-a.a,b.b-a.b,b.mark(i)-a.mark(j)});
                }
                any(s,Near,4*j+z,allow);
            }
        }
        for(int j:labels)if(j!=i&&!s.p.empty()) {
            int dx=digits[i][0]-digits[j][0],dy=digits[i][1]-digits[j][1];
            if(dx*dx+dy*dy>350000)continue;
            allow.clear();
            for(int e:{s.band.l,s.band.r})
                for(auto a:g.end[e])allow.push_back(a.lower(a.mark(j)+g.disc(a.q,s.band)));
            any(s,Other,j,allow);
        }
    }

    bool none(int j) {
        for(int id:leaves[j])if(cells[id].closed<0)return false;
        return true;
    }
    void propagate(int j) {
        vector<int> a;
        for(int id:leaves[j])if(cells[id].closed<0)a.push_back(id);
        if(a.empty())return;
        std::map<std::pair<int,int>,vector<int>> at;
        for(int i:labels)if(i!=j) {
            int dx=digits[i][0]-digits[j][0],dy=digits[i][1]-digits[j][1];
            if(dx*dx+dy*dy>1400000)continue;
            for(int id:leaves[i])if(cells[id].closed<0) {
                Range h=cells[id].band;
                at[{h.l,h.r}].push_back(id);
            }
        }
        Event ev;
        ev.src=j;
        const Z high=Z(1)<<58;
        ev.local.assign(4*(g.K+1),high);
        ev.other=ev.local;
        for(int e=0;e<=g.K;e++)for(int id:a) {
            auto& p=cells[id].p;
            Range h=cells[id].band;
            Z w=g.weight(e,h);
            for(int z=0;z<4;z++) {
                auto u=g.end[e][z];
                Z b=Z(std::floor(p.minp(u)*D))-u.q+w;
                auto l=e*4+z;
                ev.other[l]=std::min(ev.other[l],b);
                if(e==h.l||e==h.r)ev.local[l]=std::min(ev.local[l],b);
            }
        }
        vector<H> allow;
        for(auto const& [key,group]:at) {
            Range h{key.first,key.second};
            allow.clear();
            for(int e=0;e<=g.K;e++) {
                const auto& col=e==h.l||e==h.r?ev.other:ev.local;
                Z w=g.weight(e,h);
                for(int z=0;z<4;z++)if(col[e*4+z]!=high)
                    allow.push_back(g.end[e][z].lower(col[e*4+z]+w));
            }
            for(int id:group)any(cells[id],Pair,j,allow);
        }
        trace.send(std::move(ev));
    }
    void start(int count) {
        g=Grid(count);
        for(int i:labels)for(int k=0;k<count;k++) {
            int id=int(cells.size());
            leaves[i].push_back(id);
            cells.push_back(Cell{i,{k,k+1},{}});
            basic(cells.back(),true);
        }
    }
    void refine() {
        trace.refine();
        g=Grid(2*g.K);
        for(int i:labels) {
            vector<int> row;
            for(int id:leaves[i]) {
                Range h=cells[id].band;
                h={h.l*2,h.r*2};
                if(cells[id].closed>=0) {
                    row.push_back(id);
                    continue;
                }
                int m=(h.l+h.r)/2;
                for(int r=0;r<2;r++) {
                    int nid=int(cells.size());
                    Cell n{i,r?Range{m,h.r}:Range{h.l,m},cells[id].p};
                    row.push_back(nid);
                    cells.push_back(std::move(n));
                    basic(cells.back(),false);
                }
            }
            leaves[i]=std::move(row);
        }
    }
    void boxes(const char* path) const {
        if(!path)return;
        std::ofstream out(path);
        for(int j:labels)for(int id:leaves[j])if(cells[id].closed<0) {
            auto& s=cells[id];
            auto loX=s.p.minp({1,0,1}), hiX=-s.p.minp({-1,0,1});
            auto loY=s.p.minp({0,1,1}), hiY=-s.p.minp({0,-1,1});
            out<<j<<" "<<s.band.l<<" "<<g.K<<" "
               <<Z(std::floor(loX*D))-2<<" "<<Z(std::ceil(hiX*D))+2<<" "
               <<Z(std::floor(loY*D))-2<<" "<<Z(std::ceil(hiY*D))+2<<"\n";
        }
    }
    int active() const {
        int x=0;
        for(int i:labels)for(int id:leaves[i])x+=cells[id].closed<0;
        return x;
    }
    int run(int n,int rep,int turns,bool resume=false) {
        if(resume) {
            if(n!=g.K)throw std::logic_error("wrong starting level");
            for(int j:labels)for(int id:leaves[j]) {
                if(cells[id].closed<0)basic(cells[id],false);
            }
        } else start(n);
        for(int level=n;;level*=2) {
            if(level!=n)refine();
            trace.flush();
            int stop=(level==finalSize?turns:rep);
            for(int turn=0;turn<stop;turn++) {
                int last=int(fact.size());
                for(int j:labels) {
                    for(int id:leaves[j])if(cells[id].closed<0)local(cells[id]);
                    trace.flush();
                    if(none(j))return j;
                    propagate(j);
                    for(int i:labels)if(none(i))return i;
                }
                if(std::getenv("VERBOSE"))std::cerr<<"bands "<<level<<" step "<<turn
                    <<" active "<<active()<<" facts "<<fact.size()<<" add "<<fact.size()-last<<'\n';
                if(int(fact.size())==last)break;
            }
            if(level==finalSize)break;
            if(level>finalSize/2)throw std::logic_error("expected dyadic refinement");
        }
        return -1;
    }

};
} // namespace

int main(int argc,char**argv) {
    if(argc<6||(argc-6)%3!=0)return 2;
    int mask=std::stoi(argv[1],nullptr,16), n=std::stoi(argv[2]), K=std::stoi(argv[3]);
    if(auto tol=std::getenv("SMALL"))small=std::stod(tol);
    Engine engine(mask,K);
    bool resume=false;
    int before=0;
    if(auto path=std::getenv("SEED_IN")) {
        std::ifstream seed(path);
        int start,level,early,rounds,count;
        double saved=small;
        if(!(seed>>start>>level>>early>>rounds>>small>>count)||level!=n)
            throw std::logic_error("invalid seed parameters");
        for(int i=0;i<count;i++) {
            Cut c;
            if(!(seed>>c.owner>>c.code>>c.value))throw std::logic_error("invalid seed domain");
            engine.cuts.push_back(c);
        }
        engine.finalSize=level;
        engine.trace.on=false;
        if(engine.run(start,early,rounds)!=-1)throw std::logic_error("closed seed");
        before=int(engine.fact.size());
        engine.finalSize=K;
        engine.cuts.clear();
        engine.trace=Writer{};
        small=saved;
        resume=true;
    }
    for(int i=6;i<argc;i+=3)
        engine.cuts.push_back({std::stoi(argv[i]),std::stoi(argv[i+1]),std::stoi(argv[i+2])});
    int outcome=engine.run(n,std::stoi(argv[4]),std::stoi(argv[5]),resume);
    std::cout<<argv[1]<<" "<<n<<"-"<<K<<" result "<<outcome<<" active "<<engine.active()
        <<" facts "<<engine.fact.size()-before<<" extra "<<engine.extra<<std::endl;
    engine.boxes(std::getenv("BOXES"));
    engine.trace.write(std::getenv("OUT"),n,int(engine.g.K),outcome);
}
