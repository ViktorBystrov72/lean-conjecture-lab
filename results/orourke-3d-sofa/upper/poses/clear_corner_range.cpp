// Exact range certificate for the corner at one yaw and the slab at another.
#include <array>
#include <iostream>
#include <optional>
#include <string_view>
#include <vector>

#include "polar_interval.hpp"

namespace {

using namespace polar_interval;
constexpr Bounds one{scale,scale};
constexpr Bounds four{4*scale,4*scale};
constexpr Bounds two{2*scale,2*scale};
constexpr Bounds root_half{707106,707107};
constexpr std::size_t dimensions = 7;

Integer magnitude(Bounds value) {
    return std::max(std::abs(value.lo),std::abs(value.hi));
}

bool contains_zero(Bounds a) {
    return a.lo <= 0 && a.hi >= 0;
}

Bounds divide_signed(Bounds a, Bounds b) {
    return b.hi < 0 ? (-a)/(-b) : a/b;
}

struct Jet {
    Bounds value;
    std::array<Bounds,dimensions> derivative{};

    Jet(Bounds value) : value(value) {}
};

Jet operator+(Jet a, Jet b) {
    Jet result = a.value+b.value;
    for (std::size_t i=0; i<dimensions; ++i) result.derivative[i] = a.derivative[i]+b.derivative[i];
    return result;
}

Jet operator-(Jet a) {
    Jet result = -a.value;
    for (std::size_t i=0; i<dimensions; ++i) result.derivative[i] = -a.derivative[i];
    return result;
}

Jet operator-(Jet a, Jet b) {
    return a+(-b);
}

Jet operator*(Jet a, Jet b) {
    Jet result = a.value*b.value;
    for (std::size_t i=0; i<dimensions; ++i)
        result.derivative[i] = a.derivative[i]*b.value+a.value*b.derivative[i];
    return result;
}

Jet operator/(Jet a, Jet b) {
    Jet result = divide_signed(a.value,b.value);
    for (std::size_t i=0; i<dimensions; ++i)
        result.derivative[i] = divide_signed(a.derivative[i]-result.value*b.derivative[i],b.value);
    return result;
}

Jet square(Jet a) {
    Jet result = polar_interval::square(a.value);
    for (std::size_t i=0; i<dimensions; ++i) result.derivative[i] = two*a.value*a.derivative[i];
    return result;
}

Jet sqrt(Jet a) {
    Jet result = polar_interval::sqrt(a.value);
    for (std::size_t i=0; i<dimensions; ++i) result.derivative[i] = a.derivative[i]/(two*result.value);
    return result;
}

struct Vector {
    Jet x, y;
};

Vector operator+(Vector a, Vector b) {
    return {a.x+b.x,a.y+b.y};
}

Vector operator-(Vector a) {
    return {-a.x,-a.y};
}

Vector operator*(Jet c, Vector a) {
    return {c*a.x,c*a.y};
}

Jet det(Vector a, Vector b) {
    return a.x*b.y-a.y*b.x;
}

Vector unit(Jet t) {
    const Jet denominator = one+square(t);
    return {(one-square(t))/denominator,(t+t)/denominator};
}

using Box = std::array<Bounds,dimensions>;

struct Certificate {
    Integer min_weight;
    Jet rhs;
};

std::optional<Certificate> enclose(Box box) {
    std::array<Jet,dimensions> variables = {box[0],box[1],box[2],box[3],box[4],box[5],box[6]};
    for (std::size_t i=0; i<dimensions; ++i) variables[i].derivative[i] = one;
    const auto [k,yaw,tilt_angle,roll_first,roll_second,pitch_first,pitch_second] = variables;
    const Vector d = sqrt(one-square(k))*unit(tilt_angle);
    const Jet denom = k*(one+k);
    const Vector W{(d.y-d.x)*root_half/k,-(d.x+d.y)*root_half/k};
    const Jet xx = one+square(d.x)/denom, off = d.x*d.y/denom;
    const Vector X{(xx-off)*root_half,(xx+off)*root_half};

    const Vector h1 = -unit(roll_first), h2 = -unit(roll_second);
    const Vector n1{-h1.y,h1.x}, n2{-h2.y,h2.x};
    const Vector p1 = unit(pitch_first), p2 = unit(pitch_second);
    const Jet cotangent = one/yaw;
    const Vector left = (p1.y/p1.x)*n1+(-cotangent/p1.x)*h1+W;
    const Vector right_without_W = (p1.y/p1.x)*n1+(yaw/p1.x)*h1;
    const Vector gap_gradient = (-(yaw+cotangent)/p1.x)*h1;
    const Vector B = p2.x*n2+(-p2.y)*W;
    const Vector N = p2.x*n2+p2.y*right_without_W;

    const Jet determinant = det(X,B);
    if (contains_zero(determinant.value) || contains_zero(gap_gradient.y.value)) return std::nullopt;
    const Jet gamma = -N.y/gap_gradient.y;
    const Jet x_weight = det(left,B)/determinant;
    const Jet slab_weight = det(X,left)/determinant;
    const Jet square_weight = gamma*gap_gradient.x+N.x;
    const Integer min_weight = std::min({square_weight.value.lo,(gamma*x_weight).value.lo,scale,
                                         (gamma*slab_weight).value.lo,gamma.value.lo,(gamma-p2.y).value.lo});

    const Jet b = sqrt(one+square(yaw))/p1.x;
    const Jet total_span = b*(one+cotangent);
    const Jet rhs = one+N.x-p2.y*b+gamma*(gap_gradient.x
        +x_weight*(one-four*d.x/k)+slab_weight*(one-four*p2.y/k)+total_span-four/k);
    return Certificate{min_weight,rhs};
}

Integer upper_at_box(const Box& box, const Jet& rhs) {
    // Fix monotone coordinates at their upper-value endpoints. Center the
    // remaining ones and use the derivative enclosure on the whole box.
    Box point;
    Integer error = 0;
    for (std::size_t i=0; i<dimensions; ++i) {
        const Bounds slope = rhs.derivative[i];
        Integer center = box[i].lo+(box[i].hi-box[i].lo)/2;
        if (slope.lo >= 0) center = box[i].hi;
        else if (slope.hi <= 0) center = box[i].lo;
        else error += up(Wide(magnitude(slope))*std::max(center-box[i].lo,box[i].hi-center),scale);
        point[i] = {center,center};
    }
    const auto sample = enclose(point);
    return sample ? std::min(rhs.value.hi,sample->rhs.value.hi+error) : rhs.value.hi;
}

bool prove(bool alternate) {
    std::vector<Box> pending{{{{860000,875000},{800000,925000},{30000,55000},
                              {348000,366000},{-130000,-110000},{31000,39000},{37000,45000}}}};
    Integer accepted = 0, seen = 0;
    Integer rhs = 0, weight = scale;
    const auto priorities = alternate ? std::array<int,7>{8,1,2,2,4,2,7}
                                      : std::array<int,7>{9,1,2,2,3,2,8};
    while (!pending.empty()) {
        Box current = pending.back();
        pending.pop_back();
        const auto bound = enclose(current);
        ++seen;
        const Integer cap = bound && bound->min_weight >= 0 ? upper_at_box(current,bound->rhs) : 0;
        if (cap < 0) {
            rhs = accepted ? std::max(rhs,cap) : cap;
            weight = std::min(weight,bound->min_weight);
            ++accepted;
            continue;
        }
        std::size_t axis = 0;
        const auto size = [&](std::size_t i) { return (current[i].hi-current[i].lo)*priorities[i]; };
        for (std::size_t i=1; i<current.size(); ++i) if (size(i)>size(axis)) axis = i;
        if (current[axis].hi-current[axis].lo <= 1 || seen > 10000000) {
            std::cerr << "The corner range has an unresolved orientation box after " << seen << " tests.\n";
            return false;
        }
        Box upper = current;
        const Integer midpoint = current[axis].lo+(current[axis].hi-current[axis].lo)/2;
        current[axis].hi = midpoint;
        upper[axis].lo = midpoint;
        pending.push_back(current);
        pending.push_back(upper);
    }
    std::cout << accepted << " leaves, " << seen << " boxes, minimum weight " << weight << '/'
              << scale << ", maximum right side " << rhs << '/' << scale << ".\n";
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    const bool alternate = argc == 2 && std::string_view(argv[1]) == "--alternate";
    if (argc > 1 && !alternate) return 1;
    return prove(alternate) ? 0 : 2;
}
