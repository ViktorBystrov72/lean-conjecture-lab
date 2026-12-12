// Independent sorted-key replay of the cross-diagonal quarter-cell count.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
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

Cube decode(Key key) {
    const int level=int(key>>40);
    if (level<0 || level>depth) throw std::runtime_error("unsupported cube level");
    const Cube c{{int((key>>26)&16383),int((key>>13)&8191),int(key&8191)},level};
    for (int axis=0;axis<3;++axis)
        if (c.p[axis]>=roots[axis]<<level) throw std::runtime_error("cube outside block");
    return c;
}

Key encode_cell(const std::array<int,3>& p) {
    return (Key(p[0])*grid+p[1])*grid+p[2];
}

Key encode_leaf(int level,const std::array<int,3>& p) {
    return (Key(level)<<40)|(Key(p[0])<<26)|(Key(p[1])<<13)|Key(p[2]);
}

class SortedOccupancy {
    std::vector<Key> leaves;
public:
    explicit SortedOccupancy(std::vector<Key> keys) : leaves(std::move(keys)) {
        std::sort(leaves.begin(),leaves.end());
    }
    bool contains(const std::array<int,3>& point) const {
        for (int level=depth;level>=0;--level) {
            const int shift=depth-level;
            std::array<int,3> ancestor{};
            for (int axis=0;axis<3;++axis) ancestor[axis]=point[axis]>>shift;
            if (std::binary_search(leaves.begin(),leaves.end(),encode_leaf(level,ancestor)))
                return true;
        }
        return false;
    }
};

bool inside(int y,int z) { return y>=1 && y<grid-1 && z>=1 && z<grid-1; }
bool old_safe(int x) {
    const int s=x-4*grid;
    return !(100*(s+1)>-101*grid && 100*s<-99*grid);
}
bool plus_safe(int x) {
    return !((x>=3679 && x<=6126)||(x>=6142&&x<=6144));
}
unsigned popcount4(unsigned x) {
    return (x&1U)+((x>>1)&1U)+((x>>2)&1U)+((x>>3)&1U);
}

} // namespace

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("usage: cross-fill-independent KEYS");
        std::ifstream input(argv[1],std::ios::binary|std::ios::ate);
        const auto bytes=input.tellg();
        if (bytes<=0||bytes%sizeof(Key)!=0||bytes/sizeof(Key)>=no_cube)
            throw std::runtime_error("invalid key file size");
        std::vector<Key> keys(bytes/sizeof(Key));
        input.seekg(0);
        input.read(reinterpret_cast<char*>(keys.data()),bytes);
        if (!input) throw std::runtime_error("cannot read key file");
        SortedOccupancy occupancy(keys);

        // The main counter uses an adaptive octree; this replay queries the
        // sorted leaf set by testing all dyadic ancestors of each point.
        std::vector<Key> events;
        for (Key key:keys) {
            const Cube c=decode(key);
            if (c.level!=depth) continue;
            const auto p=c.p;
            if (!inside(p[1],p[2])) throw std::runtime_error("bad transverse margin");

            if (old_safe(p[0])) {
                for (int step:{-1,1}) {
                    auto q=p; q[1]+=step;
                    if (q[1]<1||q[1]>=grid-1||occupancy.contains(q)) continue;
                    auto other=q; other[2]-=step;
                    if (other[2]<1||other[2]>=grid-1||!occupancy.contains(other)) continue;
                    events.push_back((encode_cell(q)<<2)|(step==1?0U:1U));
                }
            }
            if (!plus_safe(p[0])) continue;
            auto ctri=p; ++ctri[1];
            if (inside(ctri[1],ctri[2])&&!occupancy.contains(ctri)) {
                auto other=ctri; ++other[2];
                if (inside(other[1],other[2])&&occupancy.contains(other))
                    events.push_back((encode_cell(ctri)<<2)|2U);
            }
            auto dtri=p; --dtri[1];
            if (inside(dtri[1],dtri[2])&&!occupancy.contains(dtri)) {
                auto other=dtri; --other[2];
                if (inside(other[1],other[2])&&occupancy.contains(other))
                    events.push_back((encode_cell(dtri)<<2)|3U);
            }
        }

        std::sort(events.begin(),events.end());
        Key old_halves=0,new_cross=0,extra_quarters=0,filled_cells=0;
        for (std::size_t i=0;i<events.size();) {
            const Key cell=events[i]>>2;
            unsigned old_mask=0,all_mask=0,new_mask=0;
            do {
                const unsigned type=events[i]&3U;
                const unsigned mask=type==0?0b0011U:type==1?0b1100U:
                                    type==2?0b0101U:0b1010U;
                all_mask|=mask;
                if (type<2) old_mask|=mask;
                else new_mask|=mask;
                ++i;
            } while (i<events.size()&&(events[i]>>2)==cell);
            if (old_mask&0b0011U) ++old_halves;
            if (old_mask&0b1100U) ++old_halves;
            if (new_mask) {
                ++filled_cells;
                if (new_mask&0b0101U) ++new_cross;
                if (new_mask&0b1010U) ++new_cross;
                extra_quarters+=popcount4((all_mask&~old_mask)&0b1111U);
            }
        }
        if (old_halves!=3649777) throw std::runtime_error("diagonal baseline mismatch");
        const Key numerator=66149688046+extra_quarters;
        std::cout << "independent eligible cells " << filled_cells << '\n'
                  << "independent cross triangles " << new_cross << '\n'
                  << "independent new quarter units " << extra_quarters << '\n'
                  << "independent total numerator " << numerator << "/34359738368\n";
    } catch (const std::exception& error) {
        std::cerr<<error.what()<<'\n';
        return 1;
    }
}
