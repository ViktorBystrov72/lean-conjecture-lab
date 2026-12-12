// Count cross-diagonal quarter-prisms certified by the (1,1) transverse sweep.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using Key = std::uint64_t;
using Index = std::uint32_t;
constexpr Index no_cube = UINT32_MAX;
constexpr std::array<int,3> roots{64,16,16};
constexpr int depth = 7;
constexpr int grid = 2048;

struct Cube {
    std::array<int,3> position;
    int level;
};

Cube decode(Key key) {
    const Key level=key>>40;
    if (level>depth) throw std::runtime_error("unsupported cube level");
    const Cube cube{{int((key>>26)&16383),int((key>>13)&8191),int(key&8191)},int(level)};
    for (int i=0;i<3;++i)
        if (cube.position[i]>=roots[i]<<cube.level)
            throw std::runtime_error("cube outside material block");
    return cube;
}

Key cell_key(const std::array<int,3>& p) {
    return (Key(p[0])*grid+p[1])*grid+p[2];
}

class Octree {
    struct Node { Index children=0, leaf=no_cube; };
    std::vector<Node> nodes=std::vector<Node>(roots[0]*roots[1]*roots[2]);

    static Index root(const std::array<int,3>& p,int level) {
        return ((p[0]>>level)*roots[1]+(p[1]>>level))*roots[2]+(p[2]>>level);
    }
    static Index child(const std::array<int,3>& p,int bit) {
        return (((p[0]>>bit)&1)<<2)|(((p[1]>>bit)&1)<<1)|((p[2]>>bit)&1);
    }

public:
    void put(const Cube& cube,Index id) {
        Index node=root(cube.position,cube.level);
        for (int bit=cube.level-1;bit>=0;--bit) {
            if (nodes[node].leaf!=no_cube) throw std::runtime_error("overlapping base cubes");
            if (!nodes[node].children) {
                if (nodes.size()>UINT32_MAX-8) throw std::runtime_error("octree too large");
                nodes[node].children=static_cast<Index>(nodes.size());
                nodes.resize(nodes.size()+8);
            }
            node=nodes[node].children+child(cube.position,bit);
        }
        if (nodes[node].children || nodes[node].leaf!=no_cube)
            throw std::runtime_error("overlapping base cubes");
        nodes[node].leaf=id;
    }

    Index containing(const std::array<int,3>& p,int level) const {
        Index node=root(p,level);
        for (int bit=level-1;bit>=0 && nodes[node].children;--bit)
            node=nodes[node].children+child(p,bit);
        return nodes[node].leaf;
    }
};

bool inside_transverse(int y,int z) {
    return y>=1 && y<grid-1 && z>=1 && z<grid-1;
}

bool old_diagonal_region(int x) {
    const int s=x-4*grid;
    return !(100*(s+1)>-101*grid && 100*s<-99*grid);
}

bool safe_plus_axis_slab(int x) {
    return !((x>=3679 && x<=6126) || (x>=6142 && x<=6144));
}

unsigned popcount4(unsigned value) {
    return (value&1U)+((value>>1)&1U)+((value>>2)&1U)+((value>>3)&1U);
}

}  // namespace

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("usage: double-screw-cross-fill-count KEYS");
        std::ifstream input(argv[1],std::ios::binary|std::ios::ate);
        const auto bytes=input.tellg();
        if (bytes<=0 || bytes%sizeof(Key)!=0 || bytes/sizeof(Key)>=no_cube)
            throw std::runtime_error("invalid key file size");
        std::vector<Key> keys(bytes/sizeof(Key));
        input.seekg(0);
        input.read(reinterpret_cast<char*>(keys.data()),bytes);
        if (!input) throw std::runtime_error("cannot read key file");

        Octree tree;
        Key base_numerator=0;
        for (Index id=0;id<keys.size();++id) {
            const Cube cube=decode(keys[id]);
            tree.put(cube,id);
            base_numerator+=Key(1)<<(3*(depth-cube.level));
        }

        // Event code uses the low two bits for A,B,C,D and the rest for a cell.
        // A/B are old y-z half-cells. C/D are the new y+z half-cells.
        std::vector<Key> events;
        for (Key key : keys) {
            const Cube cube=decode(key);
            if (cube.level!=depth) continue;
            const auto p=cube.position;
            if (!inside_transverse(p[1],p[2]))
                throw std::runtime_error("base leaf violates the transverse margin");

            if (old_diagonal_region(p[0])) {
                for (int step : {-1,1}) {
                    auto target=p;
                    target[1]+=step;
                    if (target[1]<1 || target[1]>=grid-1 ||
                        tree.containing(target,depth)!=no_cube) continue;
                    auto other=target;
                    other[2]-=step;
                    if (other[2]<1 || other[2]>=grid-1 ||
                        tree.containing(other,depth)==no_cube) continue;
                    const unsigned type=step==1 ? 0U : 1U;
                    events.push_back((cell_key(target)<<2)|type);
                }
            }

            if (!safe_plus_axis_slab(p[0])) continue;
            // C: y<=z, joined from the negative-y and positive-z faces.
            auto c=p;
            ++c[1];
            if (inside_transverse(c[1],c[2]) &&
                tree.containing(c,depth)==no_cube) {
                auto other=c;
                ++other[2];
                if (inside_transverse(other[1],other[2]) &&
                    tree.containing(other,depth)!=no_cube)
                    events.push_back((cell_key(c)<<2)|2U);
            }
            // D: y>=z, joined from the positive-y and negative-z faces.
            auto d=p;
            --d[1];
            if (inside_transverse(d[1],d[2]) &&
                tree.containing(d,depth)==no_cube) {
                auto other=d;
                --other[2];
                if (inside_transverse(other[1],other[2]) &&
                    tree.containing(other,depth)!=no_cube)
                    events.push_back((cell_key(d)<<2)|3U);
            }
        }

        std::sort(events.begin(),events.end());
        Key old_half_cells=0,new_cross_triangles=0,extra_quarters=0,filled_cells=0;
        std::size_t i=0;
        while (i<events.size()) {
            const Key cell=events[i]>>2;
            unsigned old_mask=0,all_mask=0,new_mask=0;
            do {
                const unsigned type=static_cast<unsigned>(events[i]&3U);
                const unsigned mask=type==0 ? 0b0011U :
                                    type==1 ? 0b1100U :
                                    type==2 ? 0b0101U : 0b1010U;
                all_mask|=mask;
                if (type<2) old_mask|=mask;
                else new_mask|=mask;
                ++i;
            } while (i<events.size() && (events[i]>>2)==cell);

            const unsigned new_quarters=popcount4((all_mask&~old_mask)&0b1111U);
            if (new_mask) {
                ++filled_cells;
                extra_quarters+=new_quarters;
                new_cross_triangles+=((new_mask&0b0101U)!=0)+((new_mask&0b1010U)!=0);
            }
            old_half_cells+=((old_mask&0b0011U)!=0)+((old_mask&0b1100U)!=0);
        }

        if (old_half_cells!=3649777)
            throw std::runtime_error("replayed diagonal-prism count mismatch");
        const Key old_numerator=4*base_numerator+2*old_half_cells;
        const Key new_numerator=old_numerator+extra_quarters;
        std::cout << "base volume numerator at 2^-35 " << 4*base_numerator << '\n'
                  << "old diagonal half-cells " << old_half_cells << '\n'
                  << "cells with cross-diagonal witnesses " << filled_cells << '\n'
                  << "cross-diagonal triangles " << new_cross_triangles << '\n'
                  << "new quarter-cell volume units " << extra_quarters << '\n'
                  << "old enlarged volume " << old_numerator << "/34359738368\n"
                  << "new enlarged volume " << new_numerator << "/34359738368\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
