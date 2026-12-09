// Replay exact sign and full-body slab tests for bridge displacements.
#include <iostream>

#include "bridge_absolute.hpp"
#include "bridge_displacement.hpp"

int main() {
    using namespace polar_interval;
    constexpr Bounds k{860000,880000};
    constexpr Bounds dx{-430000,-350000}, dz{230000,340000};
    if (!bridge_displacement::excluded_tilt(dx,dz,k,4*scale)) return 1;

    const Bounds k_mixed = rational(15,17);
    const Bounds x_mixed = rational(-960,4097), z_mixed = rational(1672,4097);
    constexpr Bounds zero{0,0}, one{scale,scale};
    if (bridge_displacement::excluded_tilt(x_mixed,z_mixed,k_mixed,4*scale)) return 2;
    if (!bridge_displacement::excluded_mixed_anchor(x_mixed,z_mixed,k_mixed,4*scale)) return 8;
    if (!bridge_displacement::excluded_with_slab(x_mixed,z_mixed,k_mixed,
                                                 rational(48,73),rational(-55,73),zero,one,
                                                 4*scale)) return 3;

    if (!bridge_displacement::excluded_with_slab(rational(3,5),zero,rational(4,5),
                                                 -one,zero,zero,one,4*scale)) return 4;
    if (bridge_displacement::excluded_tilt(zero,zero,one,4*scale)
        || bridge_displacement::excluded_with_slab(zero,zero,one,-one,zero,zero,one,4*scale))
        return 5;

    const Bounds diagonal_tilt = rational(33,65)*bridge_displacement::root_half;
    const auto frame = bridge_absolute::make_frame({diagonal_tilt,diagonal_tilt,zero,zero,0});
    const Bounds five{5*scale,5*scale}, three{3*scale,3*scale};
    const Bounds half = rational(1,2), displaced = rational(17,20);
    bridge_absolute::Placement centered{{4*scale,4*scale},half,three,half};
    bridge_absolute::Placement shifted{{4*scale,4*scale},displaced,three,displaced};
    if (!bridge_absolute::restrict_core_placements(frame,centered,five)) return 6;
    if (bridge_absolute::restrict_core_placements(frame,shifted,five)) return 7;

    const Bounds inward = rational(-12,73), opposing_k = rational(71,73);
    if (bridge_displacement::excluded_tilt(inward,inward,opposing_k,4*scale)) return 9;
    if (!bridge_displacement::excluded_polar_wing_mass(inward,inward,opposing_k,4*scale,20000))
        return 10;
    const Bounds nearby{-165000,-164000}, nearby_k{972000,973000};
    if (!bridge_displacement::excluded_polar_wing_mass(nearby,nearby,nearby_k,4*scale,20000))
        return 11;

    const Bounds pitch = rational(-600,10009), transverse = rational(9991,10009);
    const Bounds lateral = rational(7,25), vertical = rational(24,25);
    const Bounds cosine = rational(117,125), sine = rational(44,125);
    const Bounds nx = rational(8319,11681), ny = rational(8200,11681);
    const Bounds x_weight = vertical*cosine+lateral*pitch*sine;
    const Bounds y_weight = lateral*cosine-vertical*pitch*sine;
    const Bounds z_weight = transverse*sine;
    const Bounds width = cosine*ny-sine*nx+cosine*nx+sine*ny;
    const auto widen = [](Bounds x) { return Bounds{x.lo-5000,x.hi+5000}; };
    if (!bridge_displacement::excluded_lower_boundary_wing_mass(widen(x_weight),widen(y_weight),
                    widen(z_weight),widen(width),4*scale,20000)) return 12;
    std::cout << "Exact interval checks pass for the wing signs and one-slab displacement tests.\n";
    std::cout << "The mixed-sign example passes the wing-pair test and fails the opposite-core test.\n";
    std::cout << "The core-height translation test accepts the centered pose and rejects the shifted one.\n";
    std::cout << "A polar orientation with two negative components passes the point test and fails the combined wing-mass test.\n";
    std::cout << "The three wall deficits exclude a one-slab boundary neighborhood at wing mass 1/50.\n";
}
