// Minimum of each integer affine form over the corners of a cell union.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <vector>

using Integer = std::int64_t;
using Point = std::array<Integer, 3>;

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::ifstream hull(argv[1]);
    std::vector<Point> vertices;
    Point p;
    while (hull >> p[0] >> p[1] >> p[2]) vertices.push_back(p);
    if (vertices.empty() || !hull.eof()) return 1;

    // The first coordinate already ranges over both ends of each occupied
    // column. The data uses the lower corner in the other two coordinates.
    Integer a, b, c, d;
    while (std::cin >> a >> b >> c >> d) {
        Integer minimum = std::numeric_limits<Integer>::max();
        for (auto [x, y, z] : vertices) {
            minimum = std::min(minimum, a*x + b*y + c*z);
        }
        std::cout << minimum + std::min<Integer>(0, b) + std::min<Integer>(0, c) + d << '\n';
    }
    return !std::cin.eof();
}
