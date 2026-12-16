// Independently reconstruct one lattice section and check the added columns.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <vector>

#include "../section_hulls.hpp"

using sofa_sections::Integer;
using sofa_sections::Vertex;

namespace {

constexpr int longitudinal = 32768;
constexpr int transverse = 4096;
constexpr int station = 32768;
constexpr int scale = 1 << 24;
constexpr int step = scale / transverse;

struct Plane {
    Integer v, w, offset;

    Integer value(Vertex p) const {
        return v * p[0] + w * p[1] + offset;
    }

    Integer minimum(Vertex low, Vertex high) const {
        return value({v < 0 ? high[0] : low[0], w < 0 ? high[1] : low[1]});
    }

    Integer maximum(Vertex low, Vertex high) const {
        return value({v < 0 ? low[0] : high[0], w < 0 ? low[1] : high[1]});
    }
};

struct Interval {
    Integer lo, hi;
    bool nonempty() const { return lo <= hi; }
};

Integer down(Integer n, Integer d) { return n / d - (n % d < 0); }
Integer up(Integer n, Integer d) { return n / d + (n % d > 0); }

Interval restrict_row(Interval span, const Plane& row, int v) {
    const Integer offset = row.offset + row.v * v;
    if (row.w > 0) span.lo = std::max(span.lo, up(-offset, row.w));
    else if (row.w < 0) span.hi = std::min(span.hi, down(offset, -row.w));
    else if (offset < 0) return {1, 0};
    return span;
}

Plane lattice_row(Plane row) {
    return {row.v * step, row.w * step,
            row.offset + (std::min<Integer>(0, row.v) + std::min<Integer>(0, row.w)) * step};
}

Integer twice_area(std::vector<Vertex> points) {
    std::sort(points.begin(), points.end());
    points.erase(std::unique(points.begin(), points.end()), points.end());
    std::vector<Vertex> lower, upper;
    for (Vertex p : points) {
        sofa_sections::extend_chain(lower, p, false);
        sofa_sections::extend_chain(upper, p, true);
    }
    return sofa_sections::twice_trapezoids(upper) - sofa_sections::twice_trapezoids(lower);
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream data(argv[1]);
    std::vector<Vertex> columns;
    Vertex low{scale, scale}, high{0, 0}, p;
    while (data >> p[0] >> p[1]) {
        for (int i = 0; i < 2; ++i) {
            if (p[i] < 0 || p[i] > scale) return 2;
            low[i] = std::min(low[i], p[i]);
            high[i] = std::max(high[i], p[i]);
        }
        columns.push_back(p);
    }
    if (!data.eof() || columns.empty()) return 2;

    int count;
    if (!(std::cin >> count) || count != 2712822) return 2;
    std::vector<Plane> single;
    std::vector<std::array<Plane, 2>> choices;
    for (int index = 0; index < count; ++index) {
        int size;
        if (!(std::cin >> size) || size < 1 || size > 2) return 2;
        std::array<Plane, 2> rows;
        bool all_columns = false;
        for (int k = 0; k < size; ++k) {
            Integer a, b, c, d;
            if (!(std::cin >> a >> b >> c >> d)) return 2;
            const Integer u = Integer(station + (a < 0)) * (scale / longitudinal);
            rows[k] = {b, c, a * u + d * scale};
            all_columns = all_columns || rows[k].minimum(low, high) >= 0;
        }
        if (!all_columns) {
            for (Vertex q : columns) {
                if (rows[0].value(q) < 0 && (size == 1 || rows[1].value(q) < 0)) {
                    std::cerr << "Column fails clause " << index << '\n';
                    return 2;
                }
            }
        }

        std::array<Plane, 2> partial;
        int partial_count = 0;
        bool full = false;
        for (int k = 0; k < size; ++k) {
            const Plane row = lattice_row(rows[k]);
            constexpr Vertex origin{0, 0}, corner{transverse - 1, transverse - 1};
            if (row.minimum(origin, corner) >= 0) {
                full = true;
                break;
            }
            if (row.maximum(origin, corner) >= 0) partial[partial_count++] = row;
        }
        if (full) continue;
        if (!partial_count) return 2;
        if (partial_count == 1) single.push_back(partial[0]);
        else choices.push_back(partial);
    }

    Integer cells = 0;
    std::vector<Vertex> baseline;
    for (int v = 0; v < transverse; ++v) {
        Interval support{0, transverse - 1};
        for (const Plane& row : single) {
            support = restrict_row(support, row, v);
            if (!support.nonempty()) break;
        }
        if (!support.nonempty()) continue;
        std::vector<Interval> allowed{support};
        for (const auto& rows : choices) {
            Interval a = restrict_row(support, rows[0], v);
            Interval b = restrict_row(support, rows[1], v);
            if (a.lo > b.lo) std::swap(a, b);
            if (a.nonempty() && b.nonempty() && b.lo <= a.hi + 1) {
                a.hi = std::max(a.hi, b.hi);
                b = {1, 0};
            }
            if ((a.lo <= support.lo && support.hi <= a.hi) ||
                (b.lo <= support.lo && support.hi <= b.hi)) continue;
            std::vector<Interval> next;
            for (Interval w : allowed) {
                for (Interval u : {a, b}) {
                    const Interval common{std::max(w.lo, u.lo), std::min(w.hi, u.hi)};
                    if (common.nonempty()) next.push_back(common);
                }
            }
            allowed = std::move(next);
            if (allowed.empty()) break;
        }
        if (allowed.empty()) continue;
        Integer bottom = transverse, top = 0;
        for (Interval w : allowed) {
            cells += w.hi - w.lo + 1;
            bottom = std::min(bottom, w.lo);
            top = std::max(top, w.hi + 1);
        }
        const int lo = static_cast<int>(bottom) * step, hi = static_cast<int>(top) * step;
        baseline.insert(baseline.end(), {{v*step,lo},{v*step,hi},{(v+1)*step,lo},{(v+1)*step,hi}});
    }
    const Integer old_area = twice_area(baseline);
    baseline.insert(baseline.end(), columns.begin(), columns.end());
    const Integer new_area = twice_area(std::move(baseline));
    std::cout << "columns " << columns.size() << '\n'
              << "cells " << cells << '\n'
              << "old_twice_area " << old_area << '\n'
              << "new_twice_area " << new_area << '\n'
              << "gain_numerator " << new_area - old_area << '\n';
    return new_area > old_area && old_area > 0 ? 0 : 2;
}
