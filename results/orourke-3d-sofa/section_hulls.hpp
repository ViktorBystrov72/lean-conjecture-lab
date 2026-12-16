#ifndef OROURKE_SOFA_SECTION_HULLS_HPP
#define OROURKE_SOFA_SECTION_HULLS_HPP

#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
#include <ostream>
#include <stdexcept>
#include <vector>

namespace sofa_sections {

using Integer = std::int64_t;
using Vertex = std::array<int, 2>;

inline void extend_chain(std::vector<Vertex>& chain, Vertex vertex, bool upper) {
    while (chain.size() >= 2) {
        const auto a = chain[chain.size()-2], b = chain.back();
        const Integer cross = Integer(b[0]-a[0])*(vertex[1]-a[1])
                            - Integer(b[1]-a[1])*(vertex[0]-a[0]);
        if (upper ? cross < 0 : cross > 0) break;
        chain.pop_back();
    }
    chain.push_back(vertex);
}

inline Integer twice_trapezoids(const std::vector<Vertex>& chain) {
    Integer result = 0;
    for (std::size_t i = 1; i < chain.size(); ++i) {
        const auto a = chain[i-1], b = chain[i];
        result += Integer(b[0]-a[0])*(a[1]+b[1]);
    }
    return result;
}

// enumerate(y,z,accept) calls accept(lo,hi) for each occupied longitudinal
// range in column (y,z). The result convexifies each transverse section.
// The caller must independently certify that this operation preserves the motion.
template <class Enumerate>
void report_hulls(int n, int nx, Enumerate enumerate, std::ostream& out) {
    const int stations = 4*nx;
    const auto empty = static_cast<std::uint16_t>(n);
    const std::size_t size = std::size_t(stations)*n;
    std::vector<std::uint16_t> minima(size, empty), maxima(size, empty);
    std::vector<int> next(stations+1);
    auto first_unassigned = [&](int i) {
        while (next[i] != i) {
            next[i] = next[next[i]];
            i = next[i];
        }
        return i;
    };

    Integer cells = 0;
    for (int y = 0; y < n; ++y) {
        // Increasing and decreasing z assign the two extremes on the first
        // visit. The disjoint chains skip all indices already assigned.
        for (bool descending : {false, true}) {
            auto& extremes = descending ? maxima : minima;
            std::iota(next.begin(), next.end(), 0);
            for (int j = 0; j < n; ++j) {
                const int z = descending ? n-1-j : j;
                enumerate(y, z, [&](int lo, int hi) {
                    if (!descending) cells += hi-lo;
                    for (int i = first_unassigned(lo); i < hi; i = next[i]) {
                        extremes[std::size_t(i)*n+y] = z;
                        next[i] = first_unassigned(i+1);
                    }
                });
            }
        }
    }

    std::vector<Vertex> lower, upper;
    lower.reserve(n+1);
    upper.reserve(n+1);
    Integer total = 0, largest = 0, current = 0;
    int components = 0;
    for (int i = 0; i < stations; ++i) {
        const std::size_t base = std::size_t(i)*n;
        lower.clear();
        upper.clear();
        for (int y = 0; y <= n; ++y) {
            const auto left = y > 0 ? minima[base+y-1] : empty;
            const auto right = y < n ? minima[base+y] : empty;
            if (std::min(left, right) == empty) continue;
            // At this transverse grid line, use the outermost vertices from
            // either incident row. Interior points cannot change the hull.
            int lo = std::min(left, right);
            int hi = left < empty ? maxima[base+y-1] : -1;
            if (right < empty) hi = std::max(hi, int(maxima[base+y]));
            extend_chain(lower, {y,lo}, false);
            extend_chain(upper, {y,hi+1}, true);
        }
        if (lower.empty()) {
            current = 0;
            continue;
        }
        const Integer area = twice_trapezoids(upper) - twice_trapezoids(lower);
        if (area <= 0) throw std::logic_error("nonempty lattice section has positive area");
        if (!current) ++components;
        current += area;
        total += area;
        largest = std::max(largest, current);
    }
    out << "cells " << cells << "\ncomponents " << components
        << "\ntotal " << total << "\nlargest " << largest
        << "\nvolume " << largest << "/" << Integer(2)*n*n*nx << '\n';
}

}  // namespace sofa_sections

#endif
