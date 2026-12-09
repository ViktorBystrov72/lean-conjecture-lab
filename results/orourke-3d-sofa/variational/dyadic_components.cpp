// Exact face connectivity and volume of the dyadic carve.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

using Key = std::uint64_t;
using Index = std::uint32_t;
constexpr Index no_cube = UINT32_MAX;
constexpr std::array<int,3> roots{64,16,16};

struct Cube {
    std::array<int,3> position;
    int level;
};

Cube decode(Key key) {
    const Key level = key>>40;
    if (level>8) throw std::runtime_error("unsupported cube level");
    const Cube cube{{int((key>>26)&16383),int((key>>13)&8191),int(key&8191)},int(level)};
    for (int i=0;i<3;++i)
        if (cube.position[i]>=roots[i]<<cube.level)
            throw std::runtime_error("cube outside material block");
    return cube;
}

struct Node {
    Index children = 0, leaf = no_cube;
};

class Octree {
    std::vector<Node> nodes = std::vector<Node>(roots[0]*roots[1]*roots[2]);

    static Index root(const std::array<int,3>& point, int level) {
        return ((point[0]>>level)*roots[1]+(point[1]>>level))*roots[2]+(point[2]>>level);
    }

    static Index child(const std::array<int,3>& point, int bit) {
        return (((point[0]>>bit)&1)<<2) | (((point[1]>>bit)&1)<<1) | ((point[2]>>bit)&1);
    }

public:
    void put(const Cube& cube, Index id) {
        Index node = root(cube.position,cube.level);
        for (int bit=cube.level-1;bit>=0;--bit) {
            if (nodes[node].leaf!=no_cube) throw std::runtime_error("overlapping cubes");
            if (!nodes[node].children) {
                if (nodes.size()>UINT32_MAX-8) throw std::runtime_error("octree too large");
                nodes[node].children = static_cast<Index>(nodes.size());
                nodes.resize(nodes.size()+8);
            }
            node = nodes[node].children+child(cube.position,bit);
        }
        if (nodes[node].children || nodes[node].leaf!=no_cube)
            throw std::runtime_error("overlapping cubes");
        nodes[node].leaf = id;
    }

    Index containing(const std::array<int,3>& point, int level) const {
        Index node = root(point,level);
        for (int bit=level-1;bit>=0 && nodes[node].children;--bit)
            node = nodes[node].children+child(point,bit);
        return nodes[node].leaf;
    }
};

class Components {
    std::vector<Index> parent;
    std::vector<Key> weight;

    Index representative(Index node) {
        while (parent[node]!=node) {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        return node;
    }

public:
    explicit Components(std::vector<Key> volume) : parent(volume.size()), weight(std::move(volume)) {
        std::iota(parent.begin(),parent.end(),Index(0));
    }

    void join(Index a, Index b) {
        a = representative(a);
        b = representative(b);
        if (a==b) return;
        if (weight[a]<weight[b]) std::swap(a,b);
        parent[b] = a;
        weight[a] += weight[b];
        weight[b] = 0;
    }

    void report(int depth, std::optional<Key> triangle_count) const {
        const Key denominator = Key(1)<<(12+3*depth);
        const auto count = std::count_if(weight.begin(),weight.end(),[](Key n) { return n>0; });
        const Key total = std::accumulate(weight.begin(),weight.end(),Key(0));
        std::cout << "components " << count << "\ntotal " << total << '/' << denominator
                  << "\nlargest " << *std::max_element(weight.begin(),weight.end()) << '/' << denominator << '\n';
        if (triangle_count) {
            if (count!=1) throw std::runtime_error("diagonal fill requires a connected base");
            std::cout << "added triangular prisms " << *triangle_count
                      << "\nenlarged volume " << 2*total+*triangle_count << '/' << 2*denominator << '\n';
        }
    }
};

Key count_diagonal_triangles(const std::vector<Key>& keys, const Octree& tree, int depth) {
    constexpr int grid = 2048;
    if (depth!=7) throw std::runtime_error("diagonal fill uses the depth-seven grid");
    Key count = 0;
    for (Key key : keys) {
        const Cube cube = decode(key);
        const int stride = 1<<(depth-cube.level);
        for (int axis : {1,2})
            if (cube.position[axis]*stride<1 || (cube.position[axis]+1)*stride>grid-1)
                throw std::runtime_error("diagonal fill requires the certified transverse margin");
        if (cube.level!=depth) continue;
        const int s = cube.position[0]-4*grid;
        if (100*(s+1)>-101*grid && 100*s<-99*grid) continue;
        for (int step : {-1,1}) {
            auto target = cube.position;
            target[1] += step;
            if (target[1]<1 || target[1]>=grid-1 || tree.containing(target,depth)!=no_cube)
                continue;
            auto other = target;
            other[2] -= step;
            if (other[2]>=1 && other[2]<grid-1 && tree.containing(other,depth)!=no_cube) ++count;
        }
    }
    return count;
}

}  // namespace

int main(int argc, char** argv) {
    try {
        const bool diagonal = argc==3 && std::string(argv[2])=="--diagonal-fill";
        if (argc!=2 && !diagonal)
            throw std::runtime_error("usage: dyadic-components KEYS [--diagonal-fill]");
        std::ifstream input(argv[1],std::ios::binary|std::ios::ate);
        const auto bytes = input.tellg();
        if (bytes<=0 || bytes%sizeof(Key)!=0 || bytes/sizeof(Key)>=no_cube)
            throw std::runtime_error("invalid key file size");
        std::vector<Key> keys(bytes/sizeof(Key));
        input.seekg(0);
        input.read(reinterpret_cast<char*>(keys.data()),bytes);
        if (!input) throw std::runtime_error("cannot read key file");
        Octree tree;
        int depth = 0;
        for (Index id=0;id<keys.size();++id) {
            const Cube cube = decode(keys[id]);
            depth = std::max(cube.level,depth);
            tree.put(cube,id);
        }
        std::vector<Key> volume;
        volume.reserve(keys.size());
        for (Key key : keys) volume.push_back(Key(1)<<(3*(depth-decode(key).level)));
        Components components(std::move(volume));
        for (Index id=0;id<keys.size();++id) {
            const Cube cube = decode(keys[id]);
            for (int axis=0;axis<3;++axis) {
                for (int step : {-1,1}) {
                    auto neighbor = cube.position;
                    neighbor[axis] += step;
                    if (neighbor[axis]<0 || neighbor[axis]>=roots[axis]<<cube.level) continue;
                    const Index other = tree.containing(neighbor,cube.level);
                    if (other!=no_cube) components.join(id,other);
                }
            }
        }
        const auto triangles = diagonal ? std::optional<Key>(count_diagonal_triangles(keys,tree,depth))
                                        : std::nullopt;
        components.report(depth,triangles);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
