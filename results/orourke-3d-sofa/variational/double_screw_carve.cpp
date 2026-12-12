// Certify entire dyadic cubes along the rational double-screw motion.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {

using Integer = std::int64_t;
using Wide = __int128_t;
using Key = std::uint64_t;
constexpr Integer coordinate = Integer(1)<<16;
constexpr Integer coefficient = Integer(1)<<36;
constexpr Integer world = coordinate*coefficient;
constexpr Integer round_error = 4*coordinate;

struct Cube {
    std::array<Integer,3> center;
    Integer half;
    int level;
};

struct Control {
    std::array<std::array<Integer,4>,3> rows;
    std::array<Integer,3> width;
};

using Step = std::array<Control,4>;

struct Trace {
    std::vector<Step> steps;
    std::vector<Integer> travel{0};
};

Trace read_trace() {
    std::size_t count;
    if (!(std::cin>>count) || count==0 || count>50000)
        throw std::runtime_error("invalid number of steps");
    Trace trace;
    trace.steps.resize(count);
    for (Step& step : trace.steps) {
        Integer displacement;
        if (!(std::cin>>displacement) || displacement<0 || displacement>coefficient
            || trace.travel.back()>(Integer(1)<<61)-displacement*coordinate)
            throw std::runtime_error("invalid step displacement");
        trace.travel.push_back(trace.travel.back()+displacement*coordinate);
        for (Control& control : step) {
            for (int i=0; i<3; ++i) {
                auto& row = control.rows[i];
                for (Integer& value : row)
                    if (!(std::cin>>value) || value<-12*coefficient || value>12*coefficient)
                        throw std::runtime_error("invalid control coefficient");
                control.width[i] = std::abs(row[0])+std::abs(row[1])+std::abs(row[2]);
                if (control.width[i]>6*coefficient)
                    throw std::runtime_error("invalid control width");
            }
        }
    }
    return trace;
}

struct Interval {
    Integer low, high;
};

std::array<Interval,3> bounding_box(const Control& control, const Cube& cube) {
    std::array<Interval,3> bounds;
    for (int i=0;i<3;++i) {
        const auto& r = control.rows[i];
        const Integer center = r[0]*cube.center[0]+r[1]*cube.center[1]
                               +r[2]*cube.center[2]+r[3]*coordinate;
        const Integer radius = cube.half*control.width[i]+round_error;
        bounds[i] = {center-radius,center+radius};
    }
    return bounds;
}

std::array<Integer,3> clearances(const std::array<Interval,3>& box) {
    const auto& [x,y,z] = box;
    const Integer right = world-x.high, ceiling = world-z.high;
    const Integer inside_x = std::min(x.low,right), inside_z = std::min(z.low,ceiling);
    return {std::min({right,y.low,world-y.high,inside_z}),
            std::min({inside_x,y.low,6*world-y.high,inside_z}),
            std::min({inside_x,y.low-5*world,6*world-y.high,z.low})};
}

bool intersects_corridor(const std::array<Interval,3>& box) {
    const auto& [x,y,z] = box;
    if (x.low>world || y.high<0 || y.low>6*world || z.high<0) return false;
    return (y.low<=world && z.low<=world) ||
           (x.high>=0 && (z.low<=world || y.high>=5*world));
}

int fitting_arms(const std::array<Integer,3>& clearance) {
    return (clearance[0]>=0) | ((clearance[1]>=0)<<1) | ((clearance[2]>=0)<<2);
}

struct Ratio {
    Integer numerator, denominator;
};

bool operator<(Ratio lhs, Ratio rhs) {
    return Wide(lhs.numerator)*rhs.denominator<Wide(rhs.numerator)*lhs.denominator;
}

// A fixed convex combination of the two wall functions separates the
// whole control hull from the forbidden quadrant for this time step.
bool separates_wedge(const Step& step, const Cube& cube, bool lower) {
    Ratio low{0,1}, high{1,1};
    const auto& point = cube.center;
    const Integer half = cube.half;
    for (const auto& control : step)
        for (Integer dx : {-half,half})
            for (Integer dy : {-half,half})
                for (Integer dz : {-half,half}) {
                    const auto eval = [&](int i) {
                        const auto& row = control.rows[i];
                        return row[0]*(point[0]+dx)+row[1]*(point[1]+dy)
                               +row[2]*(point[2]+dz)+row[3]*coordinate;
                    };
                    const Integer first = (lower ? eval(0) : world-eval(2))-round_error;
                    const Integer second = (lower ? world-eval(1) : eval(1)-5*world)-round_error;
                    if (first<0 && second<0) return false;
                    if (first<0) low = std::max(low,Ratio{-first,second-first});
                    if (second<0) high = std::min(high,Ratio{first,first-second});
                    if (high<low) return false;
                }
    return true;
}

bool certify_step(const Step& step, const Cube& cube, int allowed) {
    bool x_min = true, z_max = true, y_low = true, y_high = true;
    for (const auto& control : step) {
        const auto [x,y,z] = bounding_box(control,cube);
        if (x.high>world || y.low<0 || y.high>6*world || z.low<0) return false;
        x_min &= x.low>=0;
        z_max &= z.high<=world;
        y_low &= y.high<=world;
        y_high &= y.low>=5*world;
    }
    if (allowed==3 && !z_max) return false;
    if (allowed==6 && !x_min) return false;
    return (x_min || y_low || separates_wedge(step,cube,true))
           && (z_max || y_high || separates_wedge(step,cube,false));
}

struct Check {
    std::size_t covered;
    bool outside;
};

Check check_cube(const Trace& trace, const Cube& cube, std::size_t start, std::size_t join) {
    std::size_t i = start;
    while (i<trace.steps.size()) {
        const int allowed = !join ? 7 : i<join ? 3 : 6;
        const std::size_t end = i<join ? join : trace.steps.size();
        const Step& step = trace.steps[i];
        const auto at_start = bounding_box(step[0],cube);
        const auto clearance = clearances(at_start);
        if (!intersects_corridor(at_start)) return {i,true};
        int arms = fitting_arms(clearance)&allowed;
        Integer margin = 0;
        for (int arm=0;arm<3;++arm)
            if (arms & (1<<arm)) margin = std::max(margin,clearance[arm]);
        const Integer limit = trace.travel[i]+margin;
        if (arms && trace.travel[i+1]<=limit) {
            const auto next = std::upper_bound(trace.travel.begin()+i+2,trace.travel.begin()+end+1,limit);
            i = static_cast<std::size_t>(next-trace.travel.begin()-1);
            continue;
        }
        for (int j=1;arms && j<4;++j) arms &= fitting_arms(clearances(bounding_box(step[j],cube)));
        if (!arms && !certify_step(step,cube,allowed)) {
            return {i,!intersects_corridor(bounding_box(step[3],cube))};
        }
        ++i;
    }
    return {i,false};
}

Key cube_key(const Cube& cube) {
    const auto& [x,y,z] = cube.center;
    const Integer side = 2*cube.half;
    const Key i = (x+4*coordinate-cube.half)/side;
    const Key j = (y-cube.half)/side;
    const Key k = (z-cube.half)/side;
    return (Key(cube.level)<<40) | (i<<26) | (j<<13) | k;
}

void carve(const Trace& trace, const Cube& cube, int depth, std::size_t start, std::size_t join,
           std::vector<Key>& keys) {
    const Check check = check_cube(trace,cube,start,join);
    if (check.covered==trace.steps.size()) {
        keys.push_back(cube_key(cube));
        return;
    }
    if (check.outside || cube.level==depth) return;
    const Integer offset = cube.half/2;
    const auto& [x,y,z] = cube.center;
    for (Integer dx : {-offset,offset})
        for (Integer dy : {-offset,offset})
            for (Integer dz : {-offset,offset})
                carve(trace,{{x+dx,y+dy,z+dz},offset,cube.level+1},depth,check.covered,join,keys);
}

}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc!=4 && argc!=5)
            throw std::runtime_error("usage: double-screw-carve DEPTH THREADS KEYS [JOIN]");
        const int depth = std::stoi(argv[1]), workers = std::stoi(argv[2]);
        if (depth<0 || depth>8 || workers<1 || workers>64)
            throw std::runtime_error("depth or thread count outside supported range");
        const Trace trace = read_trace();
        const std::size_t join = argc==5 ? std::stoul(argv[4]) : 0;
        if (join>=trace.steps.size()) throw std::runtime_error("join must be an interior knot");
        std::array<std::vector<Key>,64> columns;
        std::atomic<int> next{0}, finished{0};
        const auto work = [&] {
            constexpr Integer side = coordinate/16;
            for (int ix=next++;ix<64;ix=next++) {
                for (int iy=0;iy<16;++iy)
                    for (int iz=0;iz<16;++iz)
                        carve(trace,{{-4*coordinate+ix*side+side/2,
                                      iy*side+side/2,iz*side+side/2},side/2,0},depth,0,join,columns[ix]);
                const int done = ++finished;
                if (done%8==0) std::clog << (std::to_string(done)+"/64 root columns\n");
            }
        };
        std::vector<std::thread> threads;
        for (int i=0;i<workers;++i) threads.emplace_back(work);
        for (auto& thread : threads) thread.join();
        std::array<Integer,9> counts{};
        std::ofstream output(argv[3],std::ios::binary);
        if (!output) throw std::runtime_error("cannot open key file");
        for (const auto& column : columns) {
            for (Key key : column) ++counts[key>>40];
            output.write(reinterpret_cast<const char*>(column.data()),
                         static_cast<std::streamsize>(column.size()*sizeof(Key)));
        }
        output.close();
        if (!output) throw std::runtime_error("cannot write key file");
        Integer numerator = 0;
        for (int level=0;level<=depth;++level) {
            std::cout << "level " << level << " cubes " << counts[level] << '\n';
            numerator += counts[level]<<(3*(depth-level));
        }
        std::cout << "volume " << numerator << '/' << (Integer(1)<<(12+3*depth)) << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
