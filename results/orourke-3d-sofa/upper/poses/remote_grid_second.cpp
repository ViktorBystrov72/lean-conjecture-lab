// A cut certificate for the second coefficient in REMOTE_GRID.md.
// If 45 of the 48 sites work, an entire longitudinal row of length 11
// survives. The lower part must reach both the diagonal cut and X <= 1/2.
// All coordinates below are integers in the unscaled site lattice.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

namespace {
constexpr int m = 160;
constexpr int count = 4 * m * m * m;
constexpr int sites = 48;
using Quaternion = std::array<int, 4>;
using Mask = std::uint64_t;

constexpr Mask bit(int i) { return Mask{1} << i; }

// Antipodal cells encode one rotation cell. Choose its saturated coordinate
// positive, then store the three free coordinates in increasing index order.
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
    int den, X, Y, Z;
    int x[sites], y[sites], z[sites];

    explicit Frame(const Quaternion& q) {
        const auto [a, b, c, d] = q;
        den = a*a + b*b + c*c + d*d;
        X = a*a + b*b - c*c - d*d;
        Y = 2*(b*c + a*d);
        Z = 2*(b*d - a*c);
        if (!row_fits()) return;
        for (int i = 0; i < sites; ++i) {
            const int s = i / 4, u = i / 2 % 2, v = i % 2;
            x[i] = X*s + 2*(b*c-a*d)*u + 2*(b*d+a*c)*v;
            y[i] = Y*s + (a*a-b*b+c*c-d*d)*u + 2*(c*d-a*b)*v;
            z[i] = Z*s + 2*(c*d+a*b)*u + (a*a-b*b-c*c+d*d)*v;
        }
    }

    bool row_fits() const { return 11 * std::abs(Z) <= 4 * den; }
    bool diagonal() const { return 32 * std::abs(X - std::abs(Y)) <= den; }

    // Zero means feasible. Otherwise the returned pair or triple is
    // forbidden, so every feasible subset must delete at least one of it.
    Mask violation(Mask missing) const {
        if (!row_fits()) throw std::logic_error("unavailable site coordinates");
        int r = 0;
        while (missing & bit(r)) ++r;
        int s = r, l = r, h = r;
        for (int i = r + 1; i < sites; ++i) {
            if (missing & bit(i)) continue;
            if (x[i] > x[r]) r = i;
            if (y[i] < y[s]) s = i;
            if (z[i] < z[l]) l = i;
            if (z[i] > z[h]) h = i;
        }
        if (z[h] - z[l] > 4 * den) return bit(l) | bit(h);
        for (int i = 0; i < sites; ++i)
            if (!(missing & bit(i)) && x[r] - x[i] > 4 * den && y[i] - y[s] > 4 * den)
                return bit(i) | bit(r) | bit(s);
        return 0;
    }
};

void candidates(const Frame& pose, Mask missing, int remaining, std::set<Mask>& out) {
    const Mask bad = pose.violation(missing);
    if (!remaining) {
        if (!bad) out.insert(missing);
        return;
    }
    // In the feasible case allow arbitrary further deletions to reach 45.
    for (int i = 0; i < sites; ++i) {
        if (!(missing & bit(i)) && (!bad || (bad & bit(i))))
            candidates(pose, missing | bit(i), remaining - 1, out);
    }
}

std::size_t explore(Mask missing, std::vector<unsigned char>& seen) {
    std::fill(seen.begin(), seen.end(), 0);
    std::vector<int> queue;
    auto discover = [&](int index) {
        if (seen[index]) return;
        seen[index] = 1;
        const Frame pose(center(index));
        if (!pose.row_fits() || pose.violation(missing)) return;
        if (2 * pose.X <= pose.den)
            throw std::runtime_error("candidate reached the exit cut");
        queue.push_back(index);
    };
    // All cells containing either representative of the identity.
    for (int x : {-1, 1})
    for (int y : {-1, 1})
    for (int z : {-1, 1})
        discover(index_of({m, x, y, z}));
    for (std::size_t i = 0; i < queue.size(); ++i)
        visit_neighbors(center(queue[i]), discover);
    return queue.size();
}
} // namespace

int main() {
    std::set<Mask> possible;
    int cut = 0;
    for (int i = 0; i < count; ++i) {
        const Quaternion q = center(i);
        if (index_of(q) != i) throw std::logic_error("index mismatch");
        const Frame pose(q);
        if (!pose.row_fits() || !pose.diagonal()) continue;
        ++cut;
        candidates(pose, 0, 3, possible);
    }
    std::vector<unsigned char> seen(count);
    std::uint64_t reached = 0;
    for (Mask missing : possible) reached += explore(missing, seen);
    std::cout << "rotation cells " << count << "\ncut cells " << cut
              << "\ncandidates " << possible.size() << "\nreachable lower cells "
              << reached << "\nA(2) <= 44\n";
}
