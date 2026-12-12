// Sorted-ancestor replay of the union-of-safe-slopes cross-prism count.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {

using Key=std::uint64_t;
using Index=std::uint32_t;
constexpr Index no_cube=UINT32_MAX;
constexpr std::array<int,3> roots{64,16,16};
constexpr int depth=7;
constexpr int grid=2048;
struct Cube { std::array<int,3> p; int level; };
struct Band { int lo,hi,areaNum,areaDen; };
struct Event { Key cell; unsigned band,type; };
constexpr std::array<Band,28> bands{{
    {0,3678,1,2},{3679,3819,10,21},{3820,3946,5,11},{3947,4056,10,23},
    {4057,4158,5,12},{4159,4253,2,5},{4254,4338,5,13},
    {4339,4399,10,27},{4400,4414,23,60},{4415,4487,41,110},
    {4488,4503,167,460},{4504,4551,323,880},{4552,4608,33,92},
    {4609,4611,4,11},{4612,4713,1,5},{4714,4821,9,40},
    {4822,4933,1,4},{4934,5049,11,40},{5050,5173,3,10},
    {5174,5302,13,40},{5303,5429,7,20},{5430,5558,3,8},
    {5559,5694,2,5},{5695,5837,17,40},{5838,5980,9,20},
    {5981,6126,19,40},{6127,6141,1,2},{6145,8191,1,2}
}};

Cube decode(Key key) {
    const int level=int(key>>40);
    if(level<0||level>depth) throw std::runtime_error("unsupported cube level");
    const Cube c{{int((key>>26)&16383),int((key>>13)&8191),int(key&8191)},level};
    for(int a=0;a<3;++a) if(c.p[a]>=roots[a]<<level) throw std::runtime_error("cube outside block");
    return c;
}
Key cell_key(const std::array<int,3>& p) { return (Key(p[0])*grid+p[1])*grid+p[2]; }
Key leaf_key(int level,const std::array<int,3>& p) {
    return (Key(level)<<40)|(Key(p[0])<<26)|(Key(p[1])<<13)|Key(p[2]);
}
class SortedOccupancy {
    std::vector<Key> leaves;
public:
    explicit SortedOccupancy(std::vector<Key> keys):leaves(std::move(keys)) { std::sort(leaves.begin(),leaves.end()); }
    bool contains(const std::array<int,3>& p) const {
        for(int level=depth;level>=0;--level) {
            const int shift=depth-level;
            const std::array<int,3> a{p[0]>>shift,p[1]>>shift,p[2]>>shift};
            if(std::binary_search(leaves.begin(),leaves.end(),leaf_key(level,a))) return true;
        }
        return false;
    }
    bool finest(const std::array<int,3>& p) const {
        return std::binary_search(leaves.begin(),leaves.end(),leaf_key(depth,p));
    }
};

bool inside(int y,int z) { return y>=1&&y<grid-1&&z>=1&&z<grid-1; }
bool old_diagonal_region(int x) {
    const int s=x-4*grid;
    return !(100*(s+1)>-101*grid&&100*s<-99*grid);
}
int band_of(int x) {
    for(int i=0;i<(int)bands.size();++i) if(bands[i].lo<=x&&x<=bands[i].hi) return i;
    return -1;
}

} // namespace

int main(int argc,char** argv) {
    try {
        if(argc!=2) throw std::runtime_error("usage: slope-union-independent KEYS");
        std::ifstream input(argv[1],std::ios::binary|std::ios::ate);
        const auto bytes=input.tellg();
        if(bytes<=0||bytes%sizeof(Key)!=0||bytes/sizeof(Key)>=no_cube) throw std::runtime_error("invalid key file size");
        std::vector<Key> keys(bytes/sizeof(Key));
        input.seekg(0); input.read(reinterpret_cast<char*>(keys.data()),bytes);
        if(!input) throw std::runtime_error("cannot read key file");
        SortedOccupancy occupied(keys);
        std::vector<Event> events;
        for(Key key:keys) {
            const Cube c=decode(key);
            if(c.level!=depth) continue;
            const auto p=c.p;
            if(!inside(p[1],p[2])) throw std::runtime_error("bad transverse margin");
            const int band=band_of(p[0]); if(band<0) continue;
            auto q=p; ++q[1];
            if(inside(q[1],q[2])&&!occupied.contains(q)) {
                auto other=q; ++other[2];
                if(inside(other[1],other[2])&&occupied.contains(other)) events.push_back({cell_key(q),unsigned(band),2});
            }
            q=p; --q[1];
            if(inside(q[1],q[2])&&!occupied.contains(q)) {
                auto other=q; --other[2];
                if(inside(other[1],other[2])&&occupied.contains(other)) events.push_back({cell_key(q),unsigned(band),3});
            }
        }
        std::sort(events.begin(),events.end(),[](const Event& a,const Event& b) {
            return a.cell<b.cell||(a.cell==b.cell&&a.type<b.type);
        });
        std::array<Key,bands.size()> countC{},countD{},overlap{};
        for(std::size_t i=0;i<events.size();) {
            const Key cell=events[i].cell; const unsigned band=events[i].band; unsigned mask=0;
            do {
                if(events[i].band!=band) throw std::runtime_error("conflicting union bands");
                if(mask&(1U<<events[i].type)) throw std::runtime_error("duplicate triangle event");
                mask|=1U<<events[i].type; ++i;
            } while(i<events.size()&&events[i].cell==cell);
            const int z=int(cell%grid),y=int((cell/grid)%grid),x=int(cell/(grid*grid));
            if(old_diagonal_region(x)) {
                const std::array<int,3> a{x,y-1,z},az{x,y,z-1},b{x,y+1,z},bz{x,y,z+1};
                const bool oldA=occupied.finest(a)&&occupied.contains(az);
                const bool oldB=occupied.finest(b)&&occupied.contains(bz);
                if(oldA||oldB) { ++overlap[band]; continue; }
            }
            if(mask&(1U<<2)) ++countC[band];
            if(mask&(1U<<3)) ++countD[band];
        }
        std::cout<<"band lo hi area C D overlaps\n";
        for(int i=0;i<(int)bands.size();++i) {
            const auto& b=bands[i];
            std::cout<<i<<' '<<b.lo<<' '<<b.hi<<' '<<b.areaNum<<'/'<<b.areaDen<<' '
                     <<countC[i]<<' '<<countD[i]<<' '<<overlap[i]<<'\n';
        }
        std::cout<<"independent total C "<<std::accumulate(countC.begin(),countC.end(),Key(0))<<'\n'
                 <<"independent total D "<<std::accumulate(countD.begin(),countD.end(),Key(0))<<'\n'
                 <<"independent total overlaps "<<std::accumulate(overlap.begin(),overlap.end(),Key(0))<<'\n';
    } catch(const std::exception& error) { std::cerr<<error.what()<<'\n'; return 1; }
}
