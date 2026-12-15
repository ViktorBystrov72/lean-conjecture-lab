// The one transfer test of TUNNEL_PHASE.md on the maximizing witness at
// level two of REMOTE_GRID.md.  The selection is the 44 sites of the
// grid note, all 48 sites of the box 12 by 2 by 2 except the four
// sites (i,0,k) with i in {0,11} and k in {0,1}.  The program reports
// the number of cells that pass each label, the number of switch
// cells, the two label restricted reachable sets, and the length of
// the walk with one transfer that the test produces.
//
// All comparisons are integer comparisons in the unscaled lattice.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {

constexpr int m = 160;
constexpr int count = 4 * m * m * m;
constexpr int sites = 48;
constexpr int n = 2;
using Quaternion = std::array<int, 4>;

constexpr std::uint64_t bit(int i) { return std::uint64_t{1} << i; }

// The four sites deleted by the maximizing selection of REMOTE_GRID.md.
constexpr std::uint64_t missing = bit(0) | bit(1) | bit(44) | bit(45);

// Antipodal cells encode one rotation cell. Choose its saturated
// coordinate positive, then store the three free coordinates in
// increasing index order.
int index_of(const Quaternion& q) {
    int face = -1;
    for (int i = 0; i < 4; ++i) {
        if (std::abs(q[i]) == m) {
            if (face != -1) throw std::logic_error("two saturated coordinates");
            face = i;
        } else if (std::abs(q[i]) >= m || q[i] % 2 == 0) {
            throw std::logic_error("invalid free coordinate");
        }
    }
    if (face < 0) throw std::logic_error("missing face");
    const int sign = q[face] > 0 ? 1 : -1;
    int index = face;
    for (int i = 0; i < 4; ++i)
        if (i != face) index = m * index + (sign * q[i] + m - 1) / 2;
    return index;
}

Quaternion center(int index) {
    const int face = index / (m * m * m);
    Quaternion q{};
    for (int i = 3; i >= 0; --i) {
        if (i == face) {
            q[i] = m;
        } else {
            q[i] = 2 * (index % m) - (m - 1);
            index /= m;
        }
    }
    return q;
}

template <typename Visit>
void visit_neighbors(const Quaternion& q, Visit visit) {
    // Each coordinate of a closed facet cell is [q_i-1,q_i+1], except
    // the fixed face coordinate. Intersect on all four possible faces.
    for (int f = 0; f < 4; ++f) {
        if (std::abs(q[f]) < m - 1) continue;
        int lo[4], hi[4];
        for (int i = 0; i < 4; ++i) {
            if (i == f) {
                lo[i] = hi[i] = q[i] < 0 ? -m : m;
            } else if (std::abs(q[i]) == m) {
                lo[i] = hi[i] = q[i] < 0 ? 1 - m : m - 1;
            } else {
                lo[i] = std::max(1 - m, q[i] - 2);
                hi[i] = std::min(m - 1, q[i] + 2);
            }
        }
        for (int a = lo[0]; a <= hi[0]; a += 2)
        for (int b = lo[1]; b <= hi[1]; b += 2)
        for (int c = lo[2]; c <= hi[2]; c += 2)
        for (int d = lo[3]; d <= hi[3]; d += 2)
            visit(index_of({a, b, c, d}));
    }
}

struct Frame {
    long long den, X, Y, Z;
    long long x[sites], y[sites], z[sites];

    explicit Frame(const Quaternion& q) {
        const auto [a, b, c, d] = q;
        den = a * a + b * b + c * c + d * d;
        X = a * a + b * b - c * c - d * d;
        Y = 2 * (b * c + a * d);
        Z = 2 * (b * d - a * c);
        for (int i = 0; i < sites; ++i) {
            if (missing & bit(i)) continue;
            const int s = i / 4, u = i / 2 % 2, v = i % 2;
            x[i] = X * s + 2 * (b * c - a * d) * u + 2 * (b * d + a * c) * v;
            y[i] = Y * s + (a * a - b * b + c * c - d * d) * u + 2 * (c * d - a * b) * v;
            z[i] = Z * s + 2 * (c * d + a * b) * u + (a * a - b * b - c * c + d * d) * v;
        }
    }
};

// The lower label: the span along the third axis is at most the
// tolerance, and every site is either within the tolerance of the
// largest first coordinate or within the tolerance of the smallest
// second coordinate.
bool lower(const Frame& pose) {
    const long long limit = (n + 2) * pose.den;
    long long lo_z = 0, hi_z = 0, hi_x = 0, lo_y = 0;
    bool first = true;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (first) { lo_z = hi_z = pose.z[i]; hi_x = pose.x[i]; lo_y = pose.y[i]; first = false; }
        lo_z = std::min(lo_z, pose.z[i]);
        hi_z = std::max(hi_z, pose.z[i]);
        hi_x = std::max(hi_x, pose.x[i]);
        lo_y = std::min(lo_y, pose.y[i]);
    }
    if (first) return false;
    if (hi_z - lo_z > limit) return false;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (hi_x - pose.x[i] > limit && pose.y[i] - lo_y > limit) return false;
    }
    return true;
}

// The upper label: the span along the first axis is at most the
// tolerance, and every site is either within the tolerance of the
// smallest third coordinate or within the tolerance of the largest
// second coordinate.
bool upper(const Frame& pose) {
    const long long limit = (n + 2) * pose.den;
    long long lo_x = 0, hi_x = 0, lo_z = 0, hi_y = 0;
    bool first = true;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (first) { lo_x = hi_x = pose.x[i]; lo_z = pose.z[i]; hi_y = pose.y[i]; first = false; }
        lo_x = std::min(lo_x, pose.x[i]);
        hi_x = std::max(hi_x, pose.x[i]);
        lo_z = std::min(lo_z, pose.z[i]);
        hi_y = std::max(hi_y, pose.y[i]);
    }
    if (first) return false;
    if (hi_x - lo_x > limit) return false;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (pose.z[i] - lo_z > limit && hi_y - pose.y[i] > limit) return false;
    }
    return true;
}

// The tube condition: the spans along the first and the third axis
// are both at most the tolerance.  By the tunnel lemma this is the
// same as passing both labels.
bool tube(const Frame& pose) {
    const long long limit = (n + 2) * pose.den;
    long long lo_x = 0, hi_x = 0, lo_z = 0, hi_z = 0;
    bool first = true;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (first) { lo_x = hi_x = pose.x[i]; lo_z = hi_z = pose.z[i]; first = false; }
        lo_x = std::min(lo_x, pose.x[i]);
        hi_x = std::max(hi_x, pose.x[i]);
        lo_z = std::min(lo_z, pose.z[i]);
        hi_z = std::max(hi_z, pose.z[i]);
    }
    return !first && hi_x - lo_x <= limit && hi_z - lo_z <= limit;
}

// The terminal condition of the grid note: the span along the second
// axis is at most the tolerance.
bool terminal(const Frame& pose) {
    const long long limit = (n + 2) * pose.den;
    long long lo_y = 0, hi_y = 0;
    bool first = true;
    for (int i = 0; i < sites; ++i) {
        if (missing & bit(i)) continue;
        if (first) { lo_y = hi_y = pose.y[i]; first = false; }
        lo_y = std::min(lo_y, pose.y[i]);
        hi_y = std::max(hi_y, pose.y[i]);
    }
    return !first && hi_y - lo_y <= limit;
}

// The maximum entry distance of two rotation matrices, cross
// multiplied by the two denominators.
long long entry_distance(const Quaternion& u, const Quaternion& v) {
    const auto [a, b, c, d] = u;
    const auto [e, f, g, h] = v;
    const long long nu = a * a + b * b + c * c + d * d;
    const long long nv = e * e + f * f + g * g + h * h;
    const long long hu[3][3] = {
        {a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)},
        {2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)},
        {2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d}};
    const long long hv[3][3] = {
        {e * e + f * f - g * g - h * h, 2 * (f * g - e * h), 2 * (f * h + e * g)},
        {2 * (f * g + e * h), e * e - f * f + g * g - h * h, 2 * (g * h - e * f)},
        {2 * (f * h - e * g), 2 * (g * h + e * f), e * e - f * f - g * g + h * h}};
    long long best = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            const long long d = std::llabs(hu[i][j] * nv - hv[i][j] * nu);
            best = std::max(best, d);
        }
    return best;
}

} // namespace

int main() {
    std::vector<unsigned char> is_lower(count, 0), is_upper(count, 0);
    std::vector<unsigned char> is_tube(count, 0);
    long long lower_cells = 0, upper_cells = 0, switch_cells = 0, tube_cells = 0;
    long long mismatch = 0;
    for (int index = 0; index < count; ++index) {
        const Quaternion q = center(index);
        if (index_of(q) != index) throw std::logic_error("index mismatch");
        const Frame pose(q);
        const bool lo = lower(pose);
        const bool up = upper(pose);
        const bool tu = tube(pose);
        is_lower[index] = lo;
        is_upper[index] = up;
        is_tube[index] = tu;
        lower_cells += lo;
        upper_cells += up;
        switch_cells += (lo && up);
        tube_cells += tu;
        // The tunnel lemma: both labels hold exactly in the tube cells.
        if ((lo && up) != tu) ++mismatch;
    }

    // The lower label, reached from the cells that contain the identity.
    std::vector<int> lower_parent(count, -1);
    std::vector<int> queue;
    auto discover_lower = [&](int index) {
        if (lower_parent[index] != -1 || !is_lower[index]) return;
        lower_parent[index] = index;
        queue.push_back(index);
    };
    for (int x : {-1, 1})
    for (int y : {-1, 1})
    for (int z : {-1, 1})
        discover_lower(index_of({m, x, y, z}));
    for (std::size_t i = 0; i < queue.size(); ++i) {
        const Quaternion q = center(queue[i]);
        visit_neighbors(q, [&](int index) {
            if (is_lower[index] && lower_parent[index] == -1) {
                lower_parent[index] = queue[i];
                queue.push_back(index);
            }
        });
    }

    // The upper label, from the exit backwards.
    std::vector<int> upper_parent(count, -1);
    std::vector<int> upper_queue;
    for (int index = 0; index < count; ++index) {
        if (!is_upper[index]) continue;
        if (!terminal(Frame(center(index)))) continue;
        upper_parent[index] = -2;
        upper_queue.push_back(index);
    }
    for (std::size_t i = 0; i < upper_queue.size(); ++i) {
        const Quaternion q = center(upper_queue[i]);
        visit_neighbors(q, [&](int index) {
            if (is_upper[index] && upper_parent[index] == -1) {
                upper_parent[index] = upper_queue[i];
                upper_queue.push_back(index);
            }
        });
    }

    // The switch cells that the lower part reaches and the upper part
    // leaves.  These give a walk with exactly one transfer.
    std::vector<int> meet;
    for (int index = 0; index < count; ++index) {
        if (!is_lower[index] || !is_upper[index]) continue;
        if (lower_parent[index] == -1 || upper_parent[index] == -1) continue;
        meet.push_back(index);
    }

    std::cout << "rotation cells " << count << "\n"
              << "lower cells " << lower_cells << "\n"
              << "upper cells " << upper_cells << "\n"
              << "switch cells " << switch_cells << "\n"
              << "tube cells " << tube_cells << "\n"
              << "tunnel lemma mismatches " << mismatch << "\n"
              << "lower reachable " << (static_cast<long long>(queue.size())) << "\n"
              << "upper co-reachable " << (static_cast<long long>(upper_queue.size())) << "\n"
              << "switch cells meeting both " << meet.size() << "\n";

    if (meet.empty()) {
        std::cout << "no one transfer walk\n";
        return 0;
    }

    // Build the walk: the lower path to the switch cell, then the upper
    // path from the switch cell to the exit.
    const int pivot = meet.front();
    // The walk is a list of cells with their labels.  The lower part
    // runs from the entry to the switch cell, the upper part from the
    // switch cell to the exit, and the switch cell carries both labels.
    std::vector<std::pair<int, int>> walk;
    std::vector<int> lower_part;
    int index = pivot;
    while (true) {
        lower_part.push_back(index);
        if (lower_parent[index] == index) break;
        index = lower_parent[index];
    }
    std::reverse(lower_part.begin(), lower_part.end());
    for (int cell : lower_part) walk.push_back({cell, 0});
    std::vector<int> upper_part;
    index = pivot;
    while (upper_parent[index] != -2) {
        upper_part.push_back(index);
        index = upper_parent[index];
    }
    upper_part.push_back(index);
    for (int cell : upper_part) walk.push_back({cell, 1});

    long long transfers = 0;
    for (std::size_t i = 0; i + 1 < walk.size(); ++i)
        if (walk[i].second != walk[i + 1].second) ++transfers;

    // The length of the rotation path through the centres, in the
    // maximum entry metric of the criterion, and the total rotation.
    long double entry_length = 0;
    double angle_total = 0;
    for (std::size_t i = 0; i + 1 < walk.size(); ++i) {
        const Quaternion u = center(walk[i].first);
        const Quaternion v = center(walk[i + 1].first);
        const long long den_u = u[0] * u[0] + u[1] * u[1] + u[2] * u[2] + u[3] * u[3];
        const long long den_v = v[0] * v[0] + v[1] * v[1] + v[2] * v[2] + v[3] * v[3];
        entry_length += static_cast<long double>(entry_distance(u, v)) /
                        (static_cast<long double>(den_u) * den_v);
        const long long dot = u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];
        const long double cosine = std::min<long double>(1.0,
            std::abs(static_cast<long double>(dot)) /
            (std::sqrt(static_cast<long double>(den_u) * den_v)));
        angle_total += 2.0 * std::acos(static_cast<double>(cosine));
    }

    const Quaternion pivot_cell = center(pivot);
    std::cout << "walk vertices " << walk.size() << "\n"
              << "walk transfers " << transfers << "\n"
              << "switch cell " << pivot_cell[0] << " " << pivot_cell[1] << " "
              << pivot_cell[2] << " " << pivot_cell[3] << "\n"
              << "walk entry length " << static_cast<double>(entry_length) << "\n"
              << "walk rotation rad " << angle_total << "\n";
    return 0;
}
