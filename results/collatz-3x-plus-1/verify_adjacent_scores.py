"""Verification of the conclusions of adjacent-scores.md.

The file checks the conclusions of adjacent-scores.md, with the numerical
inputs taken separately from score.md: the inputs are used as data and are
never recomputed here.

Symbols used below:
  K = 43  - window length (number of consecutive odd inputs per block),
  Q       - number of odd inputs.

Only integers and fractions.Fraction are used, the standard library only, and
no search is performed: every check is an assertion about a specific row.
"""

from fractions import Fraction

# ---------------------------------------------------------------- data ----
Q = 137528045312            # q of the score table
S = 6365666462              # S of the score table
H = 2 ** 71                 # H of the score table

# ------------------------------------------------- constants of the score --
BLOCK = 43                  # length of a period, K
EPSILON = Fraction(1, 10 ** 15)
THETA0 = Fraction(3465, 1000)
THETA1 = Fraction(3466, 1000)
C0 = Fraction(3, 10)
BOUND = Fraction(-651, 100)                 # -6.51
SLOPE = Fraction(28, 5)                     # 28/5
OFFSET = Fraction(319, 100)                 # 3.19


def factorial(n):
    """Exact factorial as a plain integer."""
    result = 1
    for k in range(2, n + 1):
        result *= k
    return result


def correction(y):
    """F(y) = (x^2/2 - x^4/12)/(45*theta1) with x = c0*theta0*max(0,y)/2."""
    x = C0 * THETA0 * (y if y > 0 else Fraction(0)) / 2
    return (x * x / 2 - x ** 4 / 12) / (45 * THETA1)


def two_exponent(d):
    """floor(log2(3^d)), for negative d as well."""
    if d >= 0:
        return (3 ** d).bit_length() - 1
    return -(3 ** (-d)).bit_length()


def c_of(d):
    """C_d = 1/V_d with V_d = 3^d / 2^floor(log2 3^d)."""
    exponent = two_exponent(d)
    if d >= 0:
        return Fraction(2 ** exponent, 3 ** d)
    return Fraction(3 ** (-d), 2 ** (-exponent))


C = {d: c_of(d) for d in range(-42, 43)}


def b_bound():
    """B_h = (1+eps) max over 0<=u<h of sum_{i<h} C_{i-u}."""
    bound = [Fraction(0)] * 43
    for h in range(1, 43):
        bound[h] = (1 + EPSILON) * max(
            sum((C[i - u] for i in range(h)), Fraction(0)) for u in range(h))
    return bound


def r_bound(m):
    """R_h(m) = (1+eps) max over 0<=u<h of sum_{i<h} min(m*C_{i-u}, (3/2)^(h-i))."""
    bound = [Fraction(0)] * 43
    for h in range(1, 43):
        bound[h] = (1 + EPSILON) * max(
            sum((min(m * C[i - u], Fraction(3, 2) ** (h - i)) for i in range(h)), Fraction(0))
            for u in range(h))
    return bound


def d_values(m, c, b_bound_row, r_bound_row, u):
    """The 43 values D_{u,a}, one per a, for a fixed remainder u."""
    values = []
    for a in range(BLOCK):
        r = (u - a) % BLOCK
        values.append(m * min(b_bound_row[a] - c * a, c * (BLOCK - a))
                       + r_bound_row[r] - c * m * r)
    return values


# --------------------------------------------------------------- checks ----
def check_elementary():
    assert (2 ** 71) * 2000 < 1599 * 3 ** 45
    assert 10 ** 15 * 2 ** 72 * 500 > 799 * (10 ** 15 + 1) * 3 ** 45
    assert (1 + Fraction(199, 400)) * Fraction(401, 2000) >= Fraction(1501, 5000)
    assert (1 - Fraction(199, 400)) * Fraction(299, 500) >= Fraction(1501, 5000)


def check_vertex():
    """z + F(z) > 2862/4500 at M = 13733141/10^6."""
    m = Fraction(13733141, 10 ** 6)
    z = S * m / Q
    assert z + correction(z) > Fraction(2862, 4500)
    return m, z


def check_scalar():
    assert (1 + Fraction(1, 3 * H)) ** 45 < 1 + Fraction(1, 10 ** 15)
    assert 45 * Fraction(30, 41) + Fraction(3, 5) < 34
    assert 2 < Fraction(115, 100) ** 5
    factorial_sum = sum((Fraction(1, factorial(i)) for i in range(7)), Fraction(0))
    assert factorial_sum * Fraction(3465, 1000) > Fraction(94, 10)
    assert Q * H > (3 * 16 * H + 1) * (2121888820 + 1)
    for m in (Fraction(687, 50), Fraction(14), Fraction(16)):
        assert m * S < Q


def check_geometric():
    """Geometric sums and the two cut-offs used for the P rows."""
    geometric = 1
    for i in range(1, 7):
        geometric += Fraction(2, 3) ** i
    for i in range(1, 10):
        geometric += (Fraction(3) / (4 - Fraction(1, H))) ** i
    assert geometric < Fraction(56, 10)
    assert 16 < Fraction(3, 2) ** 7
    assert 16 < (4 - Fraction(1, H)) ** 10 / 3 ** 10
    for m in (Fraction(687, 50), Fraction(14), Fraction(16)):
        assert m * Fraction(2, 3) ** 6 - Fraction(3, 5) > 0
        assert m * (Fraction(3) / (4 - Fraction(1, H))) ** 9 - Fraction(3, 5) > 0


def check_p_rows():
    """The three P thresholds, with the neighbouring integer on the safe side."""
    rows = [(Fraction(687, 50), 2862, 591761),
            (Fraction(14), 2862, 22574864),
            (Fraction(16), 2863, 166568609)]
    for m, j, p_max in rows:
        threshold = Fraction(j, 4500)
        a = SLOPE * m - OFFSET
        b = SLOPE * m + 34
        value = (m * S - a * p_max) / Q + correction((m * S - b * p_max) / Q)
        assert value > threshold
        after = (m * S - a * (p_max + 1)) / Q + correction((m * S - b * (p_max + 1)) / Q)
        assert after <= threshold
    return rows


def check_l_rows():
    """The three L rows: R-condition, the s-means of the D rows, and z+F(y)."""
    b_bound_row = b_bound()
    rows = [(Fraction(687, 50), 2862, 151, 14, 4796384),
            (Fraction(14), 2862, 150, 2, 184887355),
            (Fraction(16), 2863, 149, 5, 1372501964)]
    for m, j, index, s, l_max in rows:
        threshold = Fraction(j, 4500)
        c = Fraction(index, 215)
        r_bound_row = r_bound(m)
        for h in range(1, 43):
            assert r_bound_row[h] - c * m * h <= BOUND
        for u in range(BLOCK):
            values = sorted(d_values(m, c, b_bound_row, r_bound_row, u))
            mean = sum(values[:s], Fraction(0)) / s
            assert mean <= BOUND
        tail = 8_800_000_000 * Fraction(115, 100) / (2 ** (index - 139) * Fraction(94, 10) * s)
        y = (m * S - c * m * l_max - m * tail) / Q
        z = (m * S - (c * m - Fraction(3, 5)) * l_max - m * tail) / Q
        assert z + correction(y) > threshold
    return rows


def main():
    if not __debug__:
        raise RuntimeError("assertions are disabled: run this file without -O")
    check_elementary()
    vertex_m, vertex_z = check_vertex()
    check_scalar()
    check_geometric()
    p_rows = check_p_rows()
    l_rows = check_l_rows()
    print("elementary inequalities, scalar bounds and geometric sums: ok")
    print("vertex row: M = %s, z = %s, z+F(z) > 2862/4500" % (vertex_m, vertex_z))
    print("P rows (M, J, P_max):")
    for m, j, p_max in p_rows:
        print("   M = %-8s J = %d  P = %d" % (str(m), j, p_max))
    print("L rows (M, J, j, s, L):")
    for m, j, index, s, l_max in l_rows:
        print("   M = %-8s J = %d  j = %d  s = %d  L = %d" % (str(m), j, index, s, l_max))


if __name__ == "__main__":
    main()
