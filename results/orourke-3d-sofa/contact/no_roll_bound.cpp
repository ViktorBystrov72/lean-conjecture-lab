// Exact upper certificate for two separated planar turns without axial roll.
// All coordinates are outward-rounded integer intervals in units of 1/32768.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
constexpr int scale = 32768;

constexpr int ceiling(int a, int b) {
    return a >= 0 ? (a+b-1)/b : a/b;
}

constexpr int floor_ratio(int a, int b) {
    return -ceiling(-a,b);
}

struct Range { int lo, hi; };
using Box = std::array<Range,5>;
using Cell = std::array<Range,6>;

struct Grid {
    int denominator;
    std::vector<Cell> cells;
};

// theta = 45 degrees, arcsin(39/89), and its complement.
// For each orientation: cot(theta)*s and -tan(theta)*s.
constexpr std::array<int,6> numerator{1,-1,80,-39,39,-80};
constexpr std::array<int,6> denominator{1,1,39,80,80,39};
constexpr std::array<int,6> parameter{0,0,1,2,3,4};
constexpr int diagonal = 46341;
static_assert(Integer(diagonal)*diagonal > 2LL*scale*scale);
constexpr int first = ceiling(89*scale,39);
constexpr int second = ceiling(89*scale,80);
constexpr std::array<int,6> separation{diagonal,diagonal,first,second,second,first};

Grid make_grid(int n) {
    Grid grid{n,{}};
    for (int i = -5*n/2; i < 5*n/2; ++i) {
        // n is even and divides scale, so these are exact endpoints.
        int left = i*(scale/n), right = (i+1)*(scale/n);
        Cell cell;
        for (int j = 0; j < 6; ++j) {
            int a = numerator[j]*left, b = numerator[j]*right;
            cell[j] = {floor_ratio(std::min(a,b),denominator[j]),
                       ceiling(std::max(a,b),denominator[j])};
        }
        grid.cells.push_back(cell);
    }
    return grid;
}

bool below_target(const Box& box, const Grid& grid) {
    Integer sum = 0;
    for (const Cell& cell : grid.cells) {
        int lower = 0, upper = scale;
        for (int k = 0; k < 3; ++k) {
            int roof = -100*scale;
            for (int j : {2*k,2*k+1}) {
                const auto& shift = box[parameter[j]];
                lower = std::max(lower,cell[j].lo+shift.lo-separation[j]);
                roof = std::max(roof,cell[j].hi+shift.hi);
            }
            upper = std::min(upper,roof);
        }
        int h = std::max(0,upper-lower);
        sum += std::max(Integer(0),Integer(h)*(10*h-3*scale));
    }
    // 333/500 + sum/(10*scale^2*n) < 15/8.
    return 100*sum < 1209LL*scale*scale*grid.denominator;
}

class Certificate {
    const std::array<Grid,4> grids{make_grid(16),make_grid(64),
                                   make_grid(256),make_grid(1024)};
    std::uint64_t boxes = 0;

    void visit(Box box) {
        ++boxes;
        if (below_target(box,grids[0])) return;
        int split = 0;
        for (int i = 1; i < 5; ++i)
            if (box[i].hi-box[i].lo > box[split].hi-box[split].lo) split = i;
        const auto range = box[split];
        const int width = range.hi-range.lo;
        if (width <= scale/8 && below_target(box,grids[1])) return;
        if (width <= scale/32 && below_target(box,grids[2])) return;
        if (width <= scale/128 && below_target(box,grids[3])) return;
        if (width <= 16) throw std::runtime_error("unresolved parameter box");
        const int mid = (range.lo+range.hi)/2;
        box[split].hi = mid;
        visit(box);
        box[split] = {mid,range.hi};
        visit(box);
    }

public:
    void run() {
        visit({Range{0,13*scale/16}, Range{-4*scale,9*scale},
               Range{-scale,4*scale}, Range{-scale,4*scale}, Range{-4*scale,9*scale}});
        std::cout << "Certified boxes " << boxes << "\n";
        if (boxes != 5482657) throw std::runtime_error("unexpected subdivision count");
    }
};

int main() {
    Certificate{}.run();
}
