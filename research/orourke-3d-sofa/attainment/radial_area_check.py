"""Independent rational tests for RADIAL_AREA.md."""

from fractions import Fraction as Q
from itertools import product


def mul(x, y):
    """Product of power series to order two."""
    return tuple(sum(x[j]*y[k-j] for j in range(k+1)) for k in range(3))


def div(x, y):
    z = []
    for k in range(3):
        z.append((x[k]-sum(z[j]*y[k-j] for j in range(k)))/y[0])
    return tuple(z)


def strip():
    # Use the rational circle parameter v. Derivatives below are
    # reconstructed from series in an increment of t.
    for j in range(1, 101):
        v = Q(j, 600)
        s = 2*v/(1-v*v)
        t = 2*v/(1+v*v)
        w = (1+v*v)/(1-v*v)-1
        assert 0 < t < Q(1, 3)
        assert (1+w)**2 == 1+s*s and t == s/(1+w)
        assert s*t-2*w == -w*w/(1+w)
        X = ((t+t*t)/4, (1+2*t)/4, Q(1, 4))
        U = (t-X[0], 1-X[1], -X[2])
        dx = (X[1], 2*X[2], Q(0))
        du = (U[1], 2*U[2], Q(0))
        width = div(mul(U, du), dx)
        assert mul(width, dx) == mul(U, du)
        h = X[1]
        curvature = 2*(width[2]-X[2]*width[1]/h)/(h*h)
        assert curvature == -3*(h*(1-h)-U[0]/2)/(2*h**5)
        assert curvature < 0 and width[0] > 0 and X[0] < U[0]
        assert width[0]/X[0] <= 9
        # The longitudinal derivatives of the two supports in s are
        # X and U. Differentiate the difference of radial defects.
        speed = 1/(1+w)**3
        diff = speed*s*(X[1]-U[1])-(X[0]-U[0])
        assert diff == (t**3+t**2*(1-2*t*t))/2
        assert diff > 0
    return j


def defect():
    n = 0
    for p, m, a, e in product(range(1, 13), range(1, 10),
                              range(16), (Q(1), Q(1, 8), Q(1, 257))):
        # At radius r take F(u)=speed*u-A locally. Directly
        # differentiate r^2/(F(r)+e) as a series.
        r, F, A = Q(p, 8), Q(m, 5), Q(a, 4)
        speed = (F+A)/r
        radius = (r, Q(1), Q(0))
        g = div(mul(radius, radius), (F+e, speed, Q(0)))
        d = F-A
        assert g[1]/r == (d+2*e)/(F+e)**2
        price = d*d*(F+A+2*e)/((F+e)*(A+e))**2
        assert d/(A+e)**2-g[1]/r+2*e/(F+e)**2 == price >= 0
        if A:
            g = div(mul(radius, radius), (F, speed, Q(0)))
            dot = g[1]*r
            k = F/r**2
            cost = r*r*d*d*(F+A)/(F*A)**2
            bound = k*dot**2/2 if A <= 2*F else abs(dot)/2
            assert cost >= bound
        n += 1
    return n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    print(f"Checked {strip()} strip parameters and {defect()} radial data sets.")
