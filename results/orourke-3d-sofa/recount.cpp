// Independent count by projecting the forbidden cells onto lattice columns.
// At fixed y,z each violated clause excludes just one interval of x indices.
// A quadtree in the two column coordinates shares exclusions between columns.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#include "section_hulls.hpp"

using Int = std::int64_t;
struct Row { Int a, b, c, d; };
struct Clause { int count; std::array<Row, 2> rows; };
struct Span { int lo, hi; };  // half-open range of integer x indices
struct Candidate { int id; Span possible; };
struct Column { std::uint32_t start = 0; std::uint16_t count = 0; };
struct Run { std::uint32_t lo, hi; };
using Spans = std::vector<Span>;

// The input row describes a closed wall. D includes the exact displacement to
// the minimizing corner of a *unit lattice cell*. Failure means a*x+r < 0.
void restrict_to_negative(Span& s, Int a, Int r) {
    if (s.lo >= s.hi) return;
    Int left = a*s.lo + r;
    Int right = a*(s.hi-1) + r;
    if (left < 0 && right < 0) return;
    if (left >= 0 && right >= 0) {
        s.hi = s.lo;
    } else if (a > 0) {
        s.hi = s.lo + static_cast<int>((-left-1)/a) + 1;
    } else {
        s.lo += static_cast<int>(left/(-a)) + 1;
    }
}

void subtract(Spans& allowed, Span hole) {
    if (hole.lo >= hole.hi) return;
    for (std::size_t i = 0; i < allowed.size();) {
        auto& s = allowed[i];
        if (hole.hi <= s.lo) break;
        if (s.hi <= hole.lo) {
            ++i;
        } else if (hole.lo <= s.lo && s.hi <= hole.hi) {
            allowed.erase(allowed.begin()+i);
        } else if (s.lo < hole.lo && hole.hi < s.hi) {
            int end = s.hi;
            s.hi = hole.lo;
            allowed.insert(allowed.begin()+i+1, {hole.hi, end});
            break;
        } else {
            if (hole.lo <= s.lo) s.lo = hole.hi;
            else s.hi = hole.lo;
            ++i;
        }
    }
}

bool intersects(Span p, const Spans& ranges) {
    if (p.lo >= p.hi) return false;
    for (Span s : ranges) {
        if (s.lo >= p.hi) break;
        if (p.lo < s.hi) return true;
    }
    return false;
}

class Columns {
    int n, nx;
    std::vector<Clause> clauses;
    std::vector<Column> columns;
    std::vector<Run> runs;

    void store(int y, int z, int size, const Spans& allowed) {
        if (allowed.empty()) return;
        for (int j = z; j < z+size; ++j) {
            for (int i = y; i < y+size; ++i) {
                if (runs.size() + allowed.size() > std::numeric_limits<std::uint32_t>::max() ||
                    allowed.size() > std::numeric_limits<std::uint16_t>::max())
                    throw std::overflow_error("too many runs");
                columns[j*n+i] = {static_cast<std::uint32_t>(runs.size()),
                                  static_cast<std::uint16_t>(allowed.size())};
                for (Span s : allowed)
                    runs.push_back({static_cast<std::uint32_t>(s.lo), static_cast<std::uint32_t>(s.hi)});
            }
        }
    }

    void visit(int y, int z, int size, const std::vector<int>& active, Spans allowed) {
        std::vector<Candidate> candidates;
        for (int id : active) {
            const auto& clause = clauses[id];
            Span possible = {allowed.front().lo, allowed.back().hi};
            Span certain = possible;
            for (int j = 0; j < clause.count; ++j) {
                Row row = clause.rows[j];
                Int base = row.d + row.b*y + row.c*z;
                Int dy = row.b*(size-1), dz = row.c*(size-1);
                restrict_to_negative(possible, row.a, base+std::min<Int>(0,dy)+std::min<Int>(0,dz));
                restrict_to_negative(certain, row.a, base+std::max<Int>(0,dy)+std::max<Int>(0,dz));
            }
            subtract(allowed, certain);
            if (allowed.empty()) return;
            if (size > 1 && intersects(possible, allowed)) candidates.push_back({id,possible});
        }
        std::vector<int> next;
        for (const Candidate& c : candidates)
            if (intersects(c.possible,allowed)) next.push_back(c.id);
        if (next.empty()) {
            store(y,z,size,allowed);
            return;
        }
        int half = size/2;
        for (int dz : {0,half})
            for (int dy : {0,half}) visit(y+dy,z+dz,half,next,allowed);
    }

public:
    Columns(int transverse, int longitudinal, std::vector<Clause> input)
        : n(transverse), nx(longitudinal), clauses(std::move(input)), columns(n*n) {}

    void report(bool column_bounds, bool section_hulls) {
        std::vector<int> all;
        for (std::size_t i=0; i<clauses.size(); ++i) all.push_back(static_cast<int>(i));
        visit(0,0,n,all,{{0,4*nx}});
        if (section_hulls) {
            auto enumerate = [&](int y, int z, auto accept) {
                const auto column = columns[z*n+y];
                for (int k = 0; k < column.count; ++k) {
                    const auto run = runs[column.start+k];
                    accept(run.lo,run.hi);
                }
            };
            sofa_sections::report_hulls(n,nx,enumerate,std::cout);
            return;
        }
        // Directional support only needs the two extreme x coordinates in
        // each nonempty transverse column, even when it has several runs.
        if (column_bounds) {
            for (int z=0; z<n; ++z) {
                for (int y=0; y<n; ++y) {
                    const Column column = columns[z*n+y];
                    if (!column.count) continue;
                    std::cout << runs[column.start].lo << " "
                              << runs[column.start+column.count-1].hi << " "
                              << y << " " << z << "\n";
                }
            }
            return;
        }
        // Flood whole x runs. A vertical/lateral neighbor is adjacent exactly
        // when the sets of integer x coordinates overlap.
        std::vector<bool> visited(runs.size());
        std::vector<std::pair<int,std::uint32_t>> pending;
        Int total = 0, largest = 0;
        Int components = 0;
        for (int c=0; c<n*n; ++c) {
            const Column seed = columns[c];
            for (std::uint32_t k=0; k<seed.count; ++k) {
                auto id = seed.start+k;
                if (visited[id]) continue;
                visited[id] = true;
                pending.emplace_back(c,id);
                ++components;
                Int volume = 0;
                while (!pending.empty()) {
                    auto [col, stage] = pending.back();
                    pending.pop_back();
                    Run r = runs[stage];
                    volume += r.hi-r.lo;
                    auto enqueue = [&](int neighbor) {
                        Column t = columns[neighbor];
                        for (std::uint32_t j=0; j<t.count; ++j) {
                            auto v = t.start+j;
                            if (!visited[v] && r.lo < runs[v].hi && runs[v].lo < r.hi) {
                                visited[v] = true;
                                pending.emplace_back(neighbor,v);
                            }
                        }
                    };
                    if (col%n) enqueue(col-1);
                    if (col%n != n-1) enqueue(col+1);
                    if (col >= n) enqueue(col-n);
                    if (col+n < n*n) enqueue(col+n);
                }
                total += volume;
                largest = std::max(largest,volume);
            }
        }
        std::cout << "cells " << total << "\ncomponents " << components << "\nlargest " << largest
                  << "\nvolume " << largest << "/" << Int(n)*n*nx << "\n";
    }
};

int main(int argc, char** argv) {
    if (argc < 2) throw std::invalid_argument("provide the transverse grid denominator");
    bool column_bounds = false, section_hulls = false;
    int n=std::stoi(argv[1]), nx=n, count;
    for (int i=2; i<argc; ++i) {
        const std::string flag = argv[i];
        if (flag == "--column-bounds") column_bounds = true;
        else if (flag == "--section-hulls") section_hulls = true;
        else if (flag == "--longitudinal-grid" && i+1 < argc) nx=std::stoi(argv[++i]);
        else throw std::invalid_argument("unknown or incomplete grid option");
    }
    if (n<1 || n>8192 || (n & (n-1)) || nx<n || nx>(1<<22) || (nx & (nx-1)))
        throw std::invalid_argument("unsupported grid");
    if (column_bounds && section_hulls)
        throw std::invalid_argument("choose one output mode");
    int ratio = nx/n;
    if (!(std::cin >> count) || count<1 || count>3000000) throw std::invalid_argument("invalid count");
    std::vector<Clause> clauses(count);
    for (auto& clause : clauses) {
        if (!(std::cin >> clause.count) || clause.count<1 || clause.count>2)
            throw std::invalid_argument("invalid clause");
        for (int j=0; j<clause.count; ++j) {
            Row& r = clause.rows[j];
            if (!(std::cin >> r.a >> r.b >> r.c >> r.d)) throw std::invalid_argument("invalid wall");
            for (Int k : {r.a,r.b,r.c,r.d})
                if (k < -1000000000 || k > 1000000000) throw std::invalid_argument("coefficient out of range");
            // Scale every cell-corner evaluation by the longitudinal denominator.
            r.b *= ratio;
            r.c *= ratio;
            r.d = nx*r.d + std::min<Int>(0,r.a) + std::min<Int>(0,r.b) + std::min<Int>(0,r.c);
        }
    }
    std::string extra;
    if (std::cin >> extra) throw std::invalid_argument("trailing data");
    Columns(n,nx,std::move(clauses)).report(column_bounds,section_hulls);
}
