"""Exact scalar certificates for PLANAR_GATE.md. Uses only the standard library."""

from fractions import Fraction as Q

V = Q("1.9294")
HALF_DIAGONAL = Q(".70711")
COSINE = Q(".9836")
HEIGHT = Q("2.084")
GRADIENT = Q(".1466")
SPLIT = Q(".145")
LARGE = Q(".675")
BMAX = Q(".738")


def check(proposition):
    if not proposition:
        raise ValueError("Failed rational comparison")


def mean(fraction, lower):
    """Lower bounds for the mean on the indicated upper fraction."""
    if not fraction:
        return
    check(0 < fraction < Q(1, 2) and lower > 0)
    check(lower**2 + 4*fraction/9 <= Q(1, 4))
    u = 1 / (24*fraction)
    v = (1-fraction)/2 - u
    if v <= u:
        check(lower <= (1-fraction)/2)
    else:
        check(lower**2 <= 4*u*v)


def slanted_box():
    check(Q(".98943")**2 + SPLIT**2 < 1)
    check(1 + (1+SPLIT/2)/Q(".98943") < HEIGHT)
    check(SPLIT/Q(".98943") < GRADIENT)
    check(V*Q(".519") > 1)
    check(COSINE**2 + Q(".18")**2 < 1)
    check(Q(".85")**2 + Q(".52")**2 < 1)
    check(2*HALF_DIAGONAL**2 > 1)
    check((HALF_DIAGONAL-Q(".68"))**3/3 < Q(".000007"))
    for p in (Q(".18"), Q(".52")):
        check(Q(".4")*p-Q(".040014")-Q(".16")*p**2/Q("1.85") > (HEIGHT-V)*p)
    # At the start of the upper tail comparison the equal-weight square
    # has greater tail integral than the axis, even rounding down.
    check(2*Q(".707")**2 < 1)
    check((Q(".707")-Q(".28"))**3/3 > (Q(".5")-Q(".28"))**2/2)
    check(COSINE-Q(".70") > Q(".28"))

    rows = [
        ("0", ".53", ".26", ".3666", ".26", ".3666"),
        (".53", ".59", ".22", ".3898", ".30", ".3415"),
        (".59", ".70", ".18", ".4100", ".32", ".3282"),
        (".70", ".70", "0", "0", ".37", ".2924"),
    ]
    last = Q(0)
    for row in rows:
        left, right, low, low_mean, high, high_mean = map(Q, row)
        check(left == last and right >= left)
        last = right
        mean(low, low_mean)
        mean(high, high_mean)
        check(low+high <= 1)
        coefficient = V-(1-low)*HEIGHT-GRADIENT*low*(1-low)/2
        for j in (left, right):
            margin = (min(coefficient, COSINE*coefficient)
                      + 2*low*(low_mean-j-HALF_DIAGONAL)
                      + 2*high*(high_mean+j-HALF_DIAGONAL)
                      - 2*max(0, HALF_DIAGONAL+j-COSINE)**3/3)
            check(margin > Q(".001"))
    check(last == Q(".70") and low == 0)
    print("Slanted box: four ranges, all endpoint margins above 1/1000.")


def coefficients(f, degree):
    """Recover monomial coefficients by Newton forward differences."""
    values = [f(Q(i)) for i in range(degree+1)]
    basis = [Q(1)]
    result = [Q(0)]*(degree+1)
    for k in range(degree+1):
        for j, b in enumerate(basis):
            result[j] += values[0]*b
        values = [v-u for u, v in zip(values, values[1:])]
        # Multiply binomial(x,k) by (x-k)/(k+1).
        basis = [(u-k*v)/(k+1) for u, v in zip([0]+basis, basis+[0])]
    for x in (Q(1, 2), Q(-2), Q(degree+1)):
        check(sum(c*x**i for i, c in enumerate(result)) == f(x))
    return result


def circle_check(name, smallest, largest, left, right, degree, expression):
    """Set t=(left+right*x)/(1+x) and clear the stated positive denominator."""
    check(0 <= left < right < 1)
    check(2*left/(1+left**2) <= smallest <= largest <= 2*right/(1+right**2))

    def polynomial(x):
        m, n = left+right*x, 1+x
        a, b, den = 2*m*n, n*n-m*m, n*n+m*m
        return expression(a/den, b/den, b, den)

    cs = coefficients(polynomial, degree)
    check(all(c > 0 for c in cs))
    print(f"{name}: {len(cs)} positive coefficients, degree {degree}.")


def middle(a, b, numerator, den):
    k = V-1/b
    area = 1+(1+a/2)/b
    width = a+(1+a)/b
    bound = k+area-k*width+k**2*a*(b+1/b)/2
    return 2*numerator**3*den**2*(V-bound)


def steep():
    """Bound the extra volume by the end witness at y = -1."""
    d, c = Q(".769"), Q(".639")
    diff = BMAX - LARGE
    check(LARGE**2+BMAX**2 > 1)
    check(d*LARGE*V > 1)
    check(c**2+d**2 < 1 and c > 0 and diff == Q(".063"))
    margin = LARGE*V - 1 - BMAX*(diff**2+diff*d+d**2/3)/(2*c)
    check(margin > Q(".15"))
    print(f"Steep range with one end point, margin {margin} > 3/20.")


def main():
    slanted_box()
    check(2*LARGE**2 < 1)
    check((1-LARGE**2)*V**2 > 1)
    circle_check("Middle", SPLIT, LARGE, Q(".0728"), Q(".38845"), 10, middle)
    steep()


if __name__ == "__main__":
    main()
