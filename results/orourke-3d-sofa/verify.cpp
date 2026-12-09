// Exact octree certificate for integer half-space clauses and face connectivity.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#include "section_hulls.hpp"

using Integer = std::int64_t;
using Point = std::array<int, 3>;

struct Wall {
    std::array<Integer,3> slope;
    Integer constant = 0, long_neg = 0, long_pos = 0, trans_neg = 0, trans_pos = 0;

    Integer at(const Point& p) const {
        return constant + Integer(slope[0])*p[0] + Integer(slope[1])*p[1]
                        + Integer(slope[2])*p[2];
    }
};
struct Clause { int size, group; std::array<Wall,2> wall; };
struct Run { int left, right, id; };
using Column = std::vector<Run>;
enum Status { impossible, partial, valid };

class Components {
    std::vector<int> parent;
    std::vector<Integer> weight;
    Integer total = 0, largest = 0, closed = 0;

    int root(int i) {
        while (i != parent[i]) {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        return i;
    }
public:
    int add(int length) {
        int id = static_cast<int>(parent.size());
        parent.push_back(id);
        weight.push_back(length);
        total += length;
        return id;
    }
    void join(int a, int b) {
        a = root(a);
        b = root(b);
        if (a == b) return;
        if (weight[a] < weight[b]) std::swap(a,b);
        parent[b] = a;
        weight[a] += weight[b];
        weight[b] = 0;
    }

    // The next z-plane can touch only this frontier. Retire the other roots
    // and carry forward one label and the accumulated volume per live root.
    void compact(std::vector<Column>& frontier) {
        std::vector<int> label(parent.size(), -1);
        std::vector<Integer> live;
        for (auto& column : frontier) {
            for (auto& run : column) {
                int r = root(run.id);
                if (label[r] < 0) {
                    label[r] = static_cast<int>(live.size());
                    live.push_back(weight[r]);
                }
                run.id = label[r];
            }
        }
        for (std::size_t i = 0; i < weight.size(); ++i) {
            if (weight[i] > 0 && label[i] < 0) {
                ++closed;
                largest = std::max(largest,weight[i]);
            }
        }
        weight.swap(live);
        parent.resize(weight.size());
        std::iota(parent.begin(),parent.end(),0);
    }
    void report(int n, int nx) {
        std::vector<Column> empty;
        compact(empty);
        std::cout << "cells " << total << "\ncomponents " << closed
                  << "\nlargest " << largest << "\nvolume " << largest
                  << "/" << Integer(n)*n*nx << "\n";
    }
};

// Runs extend along x. Runs of two face-neighbouring columns touch exactly
// when their half-open intervals of integer x indices overlap.
void connect(const Column& a, const Column& b, Components& components) {
    std::size_t i = 0, j = 0;
    while (i < a.size() && j < b.size()) {
        if (a[i].left < b[j].right && b[j].left < a[i].right)
            components.join(a[i].id,b[j].id);
        int end_a = a[i].right, end_b = b[j].right;
        if (end_a <= end_b) ++i;
        if (end_b <= end_a) ++j;
    }
}

class Carve {
    const int n, nx;
    const std::vector<Clause>& clauses;
    const int thickness;
    int slab = 0;
    // Only this slab and the preceding z-plane own run storage. Octree
    // nodes crossing a slab boundary are clipped when their runs are emitted.
    std::vector<Column> columns, previous;
    std::vector<std::vector<int>> active;
    Components components;

    Status classify(const Clause& clause, const Point& p, int x_span, int span) const {
        bool can_pass = false;
        for (int k = 0; k < clause.size; ++k) {
            const auto& wall = clause.wall[k];
            Integer value = wall.at(p);
            if (value + wall.long_neg*x_span + wall.trans_neg*span >= 0) return valid;
            can_pass |= value + wall.long_pos*x_span + wall.trans_pos*span >= 0;
        }
        return can_pass ? partial : impossible;
    }

    // Each row is evaluated at unit-cell anchors. If every row in a is no
    // larger than its counterpart in b throughout the node, a implies b.
    // Minima of the affine differences are attained at explicit corners.
    bool implies(int a, int b, const Point& p, int x_span, int span) const {
        for (int k = 0; k < clauses[a].size; ++k) {
            const auto& first = clauses[a].wall[k];
            const auto& second = clauses[b].wall[k];
            Integer minimum = second.constant - first.constant;
            for (int j = 0; j < 3; ++j) {
                Integer delta = Integer(second.slope[j]) - first.slope[j];
                int extent = j == 0 ? x_span : span;
                minimum += delta*(p[j] + (delta < 0 ? extent : 0));
            }
            if (minimum < 0) return false;
        }
        return true;
    }

    // Nearby rows in the motion often describe nearly parallel walls.
    // Checking only a short list limits work. Missing a dominance relation
    // simply keeps an additional necessary clause.
    void reduce(std::vector<int>& list, const Point& p, int x_span, int span) const {
        std::size_t kept = 0;
        for (int candidate : list) {
            std::size_t first = kept > 8 ? kept-8 : 0;
            bool redundant = false;
            for (std::size_t i = kept; i > first; --i) {
                int before = list[i-1];
                if (clauses[before].group != clauses[candidate].group) break;
                if (implies(before,candidate,p,x_span,span)) {
                    redundant = true;
                    break;
                }
            }
            if (redundant) continue;
            while (kept > first && clauses[list[kept-1]].group == clauses[candidate].group
                   && implies(candidate,list[kept-1],p,x_span,span))
                --kept;
            list[kept++] = candidate;
        }
        list.resize(kept);
    }

    void add_box(const Point& p, int x_length, int length) {
        int first = std::max(slab,p[2]), end = std::min(slab+thickness,p[2]+length);
        for (int z = first; z < end; ++z) {
            for (int y = p[1]; y < p[1]+length; ++y) {
                auto& runs = columns[(z-slab)*n+y];
                if (!runs.empty() && runs.back().right > p[0])
                    throw std::logic_error("overlapping or unordered boxes");
                if (!runs.empty() && runs.back().right == p[0])
                    runs.back().right += x_length;
                else
                    runs.push_back({p[0],p[0]+x_length,0});
            }
        }
    }

    void visit(const Point& p, int x_length, int length, int depth) {
        auto& remaining = active[depth+1];
        remaining.clear();
        for (int j : active[depth]) {
            Status status = classify(clauses[j],p,x_length-1,length-1);
            if (status == impossible) return;
            if (status == partial) remaining.push_back(j);
        }
        if (remaining.empty()) {
            add_box(p,x_length,length);
            return;
        }
        if (remaining.size() >= 12 && length >= 4) reduce(remaining,p,x_length-1,length-1);
        int x_half = x_length/2;
        if (length == 1) {
            // At one transverse cell only the longitudinal intervals split.
            visit(p,x_half,1,depth+1);
            visit({p[0]+x_half,p[1],p[2]},x_half,1,depth+1);
            return;
        }
        int half = length/2;
        for (int z : {p[2],p[2]+half}) {
            if (z >= slab+thickness || z+half <= slab) continue;
            for (int y : {p[1],p[1]+half})
                for (int x : {p[0],p[0]+x_half})
                    visit({x,y,z},x_half,half,depth+1);
        }
    }
public:
    Carve(int transverse, int longitudinal, const std::vector<Clause>& input)
      : n(transverse), nx(longitudinal), clauses(input), thickness(std::min(n,64)),
        columns(n*thickness), previous(n), active(32) {
        active[0].resize(clauses.size());
        std::iota(active[0].begin(),active[0].end(),0);
    }

    void run(bool section_hulls) {
        struct StoredColumn { std::uint32_t begin = 0, end = 0; };
        struct Extent { int lo, hi; };
        std::vector<StoredColumn> hull_columns;
        std::vector<Extent> hull_extents;
        if (section_hulls) hull_columns.resize(n*n);
        std::array<std::vector<int>,4> blocks;
        // Reuse the four coarse constraint lists on every slab.
        for (int b = 0; b < 4; ++b) {
            Point p{b*nx,0,0};
            for (int j : active[0]) {
                Status status = classify(clauses[j],p,nx-1,n-1);
                if (status == impossible) {
                    // An impossible clause excludes every cell in this block.
                    blocks[b].assign(1,j);
                    break;
                }
                if (status == partial) blocks[b].push_back(j);
            }
            reduce(blocks[b],p,nx-1,n-1);
        }
        for (slab = 0; slab < n; slab += thickness) {
            for (auto& column : columns) column.clear();
            for (int b = 0; b < 4; ++b) {
                active[0].swap(blocks[b]);
                visit({b*nx,0,0},nx,n,0);
                active[0].swap(blocks[b]);
            }
            if (section_hulls) {
                for (int z = 0; z < thickness; ++z) {
                    for (int y = 0; y < n; ++y) {
                        const auto& runs = columns[z*n+y];
                        auto& stored = hull_columns[(slab+z)*n+y];
                        if (hull_extents.size()+runs.size() > std::numeric_limits<std::uint32_t>::max())
                            throw std::overflow_error("too many section runs");
                        stored.begin = static_cast<std::uint32_t>(hull_extents.size());
                        for (const auto& run : runs) hull_extents.push_back({run.left,run.right});
                        stored.end = static_cast<std::uint32_t>(hull_extents.size());
                    }
                }
                continue;
            }
            for (int z = 0; z < thickness; ++z) {
                for (int y = 0; y < n; ++y) {
                    auto& runs = columns[z*n+y];
                    for (auto& run : runs) run.id = components.add(run.right-run.left);
                    if (y > 0) connect(runs,columns[z*n+y-1],components);
                    connect(runs,previous[y],components);
                }
                for (int y = 0; y < n; ++y) previous[y].swap(columns[z*n+y]);
                components.compact(previous);
            }
        }
        if (section_hulls) {
            auto enumerate = [&](int y, int z, auto accept) {
                const auto column = hull_columns[z*n+y];
                for (auto i = column.begin; i < column.end; ++i)
                    accept(hull_extents[i].lo,hull_extents[i].hi);
            };
            sofa_sections::report_hulls(n,nx,enumerate,std::cout);
        } else {
            components.report(n,nx);
        }
    }
};

int main(int argc, char** argv) {
    std::ios_base::sync_with_stdio(false);
    std::cin.tie(nullptr);
    if (argc < 2) throw std::invalid_argument("provide the transverse grid denominator");
    int n = std::stoi(argv[1]), nx = n;
    bool section_hulls = false;
    for (int i = 2; i < argc; ++i) {
        const std::string flag = argv[i];
        if (flag == "--section-hulls") section_hulls = true;
        else if (flag == "--longitudinal-grid" && i+1 < argc) nx = std::stoi(argv[++i]);
        else throw std::invalid_argument("unknown or incomplete grid option");
    }
    if (n<1 || n>8192 || (n & (n-1)) || nx<n || nx>(1<<22) || (nx & (nx-1)))
        throw std::invalid_argument("unsupported grid");
    int ratio = nx/n;
    int count;
    if (!(std::cin >> count) || count <= 0 || count > 3000000)
        throw std::invalid_argument("invalid clause count");
    std::vector<Clause> clauses(count);
    for (auto& cl : clauses) {
        if (!(std::cin >> cl.size) || cl.size < 1 || cl.size > 2)
            throw std::invalid_argument("invalid clause");
        // Sorting by arity and signed principal axes brings comparable walls
        // together. The exact affine implication test justifies every removal.
        cl.group = cl.size;
        for (int k = 0; k < cl.size; ++k) {
            std::array<int,4> raw;
            for (auto& c : raw)
                if (!(std::cin >> c) || c < -1000000000 || c > 1000000000)
                    throw std::invalid_argument("invalid coefficient");
            auto& wall = cl.wall[k];
            int axis = 0;
            for (int i = 0; i < 3; ++i) {
                wall.slope[i] = Integer(raw[i])*(i == 0 ? 1 : ratio);
                if (std::abs(raw[i]) > std::abs(raw[axis])) axis = i;
                if (i == 0) {
                    wall.long_neg = std::min<Integer>(0,wall.slope[i]);
                    wall.long_pos = std::max<Integer>(0,wall.slope[i]);
                } else {
                    wall.trans_neg += std::min<Integer>(0,wall.slope[i]);
                    wall.trans_pos += std::max<Integer>(0,wall.slope[i]);
                }
            }
            // Minimum over a closed cell, multiplied by the longitudinal grid.
            wall.constant = Integer(raw[3])*nx + wall.long_neg + wall.trans_neg;
            cl.group = 6*cl.group + 2*axis + (raw[axis] < 0);
        }
    }
    std::string extra;
    if (std::cin >> extra) throw std::invalid_argument("unexpected trailing data");
    std::stable_sort(clauses.begin(),clauses.end(),
                     [](const Clause& a, const Clause& b) { return a.group < b.group; });
    Carve(n,nx,clauses).run(section_hulls);
}
