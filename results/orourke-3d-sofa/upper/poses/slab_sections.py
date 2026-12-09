"""Exact area kernel for a slab test with a fixed diagonal intercept box."""

from fractions import Fraction as F


def split_at_zero(left, right, function):
    """Break one affine segment where its value changes sign."""
    a, b = function(left), function(right)
    if a * b >= 0:
        return left, right
    return left, (left * b - right * a) / (b - a), right


def integrate_minimum(left, right, first, second):
    """Integrate the smaller of two affine functions on one interval."""
    points = split_at_zero(left, right, lambda x: first(x) - second(x))
    return sum((b - a) * (min(first(a), second(a)) + min(first(b), second(b))) / 2
               for a, b in zip(points, points[1:]))


def slab_section_cap(gradient, offsets, pitch, determinant, windows, level, span):
    """Bound a tail area by transverse square chords and its actual span band.

    gradient is the reference projected gradient, offsets encloses the affine
    intercept after including the reference gradient error, and determinant
    is a positive lower bound for the joint Jacobian. windows bounds the sum
    of the two diagonal window lengths. The tail must use both windows.
    All arguments are exact rational numbers.
    """
    wide, narrow = sorted((abs(F(x)) for x in gradient), reverse=True)
    lo, hi = map(F, offsets)
    p_lo, p_hi = map(F, pitch)
    determinant, windows, level, span = map(F, (determinant, windows, level, span))
    if wide <= 0 or determinant <= 0 or lo > hi or not 0 <= p_lo <= p_hi:
        raise ValueError("invalid widths or interval endpoints")
    support = (wide + narrow) / 2
    flat = (wide - narrow) / 2
    left, right = max(-support, level - hi), min(support, span - lo)
    if left >= right:
        return F(0)

    def density(x):
        if abs(x) <= flat:
            return 1 / wide
        return (support - abs(x)) / (wide * narrow)

    def slope(x):
        # Maximize the tent min(d, 2*windows-d) over d in x + offsets.
        distance = max(0, x + lo - windows, windows - x - hi)
        return windows - 2 * level - distance

    points = sorted({left, right} | {x for x in (-flat, flat, windows - hi, windows - lo)
                                    if left < x < right})
    total = F(0)
    for a, b in zip(points, points[1:]):
        signs = split_at_zero(a, b, slope)
        for c, d in zip(signs, signs[1:]):
            p = p_hi if slope((c + d) / 2) >= 0 else p_lo

            def width(x):
                return (1 + p * slope(x)) / determinant

            positive = split_at_zero(c, d, width)
            for e, f in zip(positive, positive[1:]):
                if width((e + f) / 2) > 0:
                    total += integrate_minimum(e, f, density, width)
    return total


if __name__ == "__main__":
    cap = slab_section_cap((F(2), F(0)), (F(37, 10), F(37, 10)),
                           (F(1, 8), F(1, 8)), F(19, 10), F(283, 100), F(12, 5), F(17, 5))
    if cap != F(40501, 152000):
        raise ArithmeticError("unexpected cap in the fixed-intercept example")
    print(f"Exact fixed-intercept tail area cap {cap}")
