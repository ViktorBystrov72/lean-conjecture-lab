"""Verify the six-row certificate for a corner and two clear-height anchors."""

from fractions import Fraction as F

from bridge_end_envelopes import square_floor


def unit(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def dot(left, right):
    return sum(a*b for a, b in zip(left, right))


def coefficients():
    k, tilt = F(4588, 5213), F(2475, 5213)
    direction = unit(F(3, 70))
    dx, dz = (tilt*x for x in direction)
    assert k*k + tilt*tilt == dot(direction, direction) == 1
    root_half = F(1414213562373, 2*10**12)
    assert (2*root_half)**2 < 2 < (2*root_half+F(1, 10**12))**2
    xx = 1 + dx*dx/(k*(1+k))
    zz = 1 + dz*dz/(k*(1+k))
    cross = dx*dz/(k*(1+k))
    x = (root_half*(xx-cross), root_half*(xx+cross))
    z = (root_half*(cross-zz), root_half*(cross+zz))
    drift = (dx/k, dz/k)
    w = (root_half*(dz-dx)/k, -root_half*(dx+dz)/k)

    h1, h2 = tuple(-x for x in unit(F(5, 14))), tuple(-x for x in unit(-F(3, 25)))
    n1, n2 = (-h1[1], h1[0]), (-h2[1], h2[0])
    k1, p1 = unit(F(7, 200))
    k2, p2 = unit(F(41, 1000))
    yaw = F(37, 40)
    left = tuple((p1*u-v/yaw)/k1 + ww for u, v, ww in zip(n1, h1, w))
    right = tuple((p1*u+yaw*v)/k1 + ww for u, v, ww in zip(n1, h1, w))
    turn = square_floor(1+yaw*yaw, 10**12)
    a, b = turn/(k1*yaw), turn/k1
    slab1 = tuple(k1*u-p1*v for u, v in zip(n1, w))
    slab2 = tuple(k2*u-p2*v for u, v in zip(n2, w))
    return k, x, z, drift, left, right, a, b, p1, p2, slab1, slab2


def check():
    k, x, z, drift, left, right, a, b, p1, p2, slab1, slab2 = coefficients()
    # Each inequality is a row in (corner height above one, u1, u2, v1, v2).
    rows = (
        ((0, 0, 0, -1, 0), F(1)),
        ((0, *x, *x), 1-4*drift[0]),
        ((-p2/k, 0, 0, *slab2), 1-4*p2/k),
        ((0, *slab2, *slab2), 1-4*p2/k),
        ((1/k, -left[0], -left[1], 0, 0), a),
        ((-1/k, 0, 0, -right[0], -right[1]), b-4/k),
    )
    weights = tuple(F(n, 1000) for n in (956, 635, 1000, 362, 801, 719))
    computed = [sum(t*row[0][i] for t, row in zip(weights, rows)) for i in range(5)]
    minimum = min(0, 4*computed[0]) - sum(map(abs, computed[1:]))
    error = F(1, 200) + F(1, 10**9)
    rhs = sum(t*(row[1] + (error if i else 0))
              for i, (t, row) in enumerate(zip(weights, rows)))
    assert minimum - rhs > F(3, 1000)

    # The two-anchor displacement test alone accepts the nominal coefficients.
    delta = (-F(79, 80), -F(4517, 10000))
    displacement = delta + (4*drift[0]+dot(x, delta), 4*drift[1]+dot(z, delta),
                            4*p1/k+dot(slab1, delta), 4*p2/k+dot(slab2, delta))
    assert max(map(abs, displacement)) < F(9991, 10000)
    print("Six-row contradiction margin above 0.003 with row error 0.005.")
    print("The nominal two-anchor polygon accepts the stated rational displacement.")


def check_wing_projection():
    k, x, z = F(15, 17), F(-960, 4097), F(1672, 4097)
    assert k*k + x*x + z*z == 1
    root_lo, root_hi = F(1414213, 10**6), F(1414214, 10**6)
    assert root_lo**2 < 2 < root_hi**2
    xx = 1+x*x/(k*(1+k))
    zz = 1+z*z/(k*(1+k))
    xz = x*z/(k*(1+k))
    ax, az = (xx-xz, xx+xz), (xz-zz, xz+zz)
    assert F(4,5)*ax[0] - F(3,5)*ax[1] > 0
    assert F(4,5)*ax[1] - F(3,5)*ax[0] > 0
    assert -4*x/k - root_hi*F(5,7)*xx > F(18,1000)

    for separation, normal in (((F(1,2), F(1)), (F(4,5), F(3,5))),
                               ((F(1), F(1,2)), (F(3,5), F(4,5)))):
        assert dot(separation,normal) == 1
        for component, row in ((x,ax), (z,az)):
            value = dot(separation,row)
            assert 4*component/k + min(value/root_lo,value/root_hi) > 0
    print("Joint wing projection gap above 0.018. Each single slab admits a wing pair.")


if __name__ == "__main__":
    check()
    check_wing_projection()
