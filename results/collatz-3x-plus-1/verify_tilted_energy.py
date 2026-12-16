"""Rational certificates for the two bounds in tilted-energy.md.

The large polynomial product is an exact integer square. Decimal is used
as a fast base-ten integer multiplier with both rounding traps enabled.
No Fourier transform or floating-point logarithm is used by the checker.
"""

from __future__ import annotations

from decimal import Decimal, Inexact, Rounded, localcontext
from fractions import Fraction as F
from typing import NamedTuple

BLOCK = 18
UNIT = 10**14
DELTA = F(1, 100000)


class Price(NamedTuple):
    weight: F
    energy: int
    log_upper: F


def counts(b: int) -> bytearray:
    """Odd counts indexed by the normalized binary numerator residue."""
    if not 0 <= b <= 255:
        raise ValueError("a byte count needs a width between 0 and 255")
    c = bytearray(1)
    for _ in range(b):
        row = bytearray(2*len(c))
        row[::2] = c
        row[1::2] = bytes(1+c[3*i % len(c)] for i in range(len(c)))
        c = row
    return c


def cyclic_energy(a: list[int]) -> int:
    """Sum of squares of the coefficients of a*a modulo Z**len(a)-1."""
    if not a or min(a) < 0:
        raise ValueError("expected a nonempty vector of nonnegative integers")
    slot = len(str(sum(a)**2))
    length = slot*len(a)
    packed = Decimal("".join(str(v).zfill(slot) for v in a))
    with localcontext() as ctx:
        ctx.prec = 2*length
        ctx.Emax = 2*length
        ctx.traps[Inexact] = True
        ctx.traps[Rounded] = True
        raw = format(packed*packed, "f").zfill(2*length)
    if len(raw) != 2*length or int(raw[:slot]):
        raise ArithmeticError("invalid product length or carries")
    # The highest occupied slot gives a[0]**2. The final slot is zero
    # after the shift because the linear product has degree 2*n-2.
    raw = raw[slot:]+"0"*slot
    return sum((int(raw[j:j+slot])+int(raw[length+j:length+j+slot]))**2
               for j in range(0, length, slot))


def _near_log(y: F) -> tuple[F, F]:
    if not 1 <= y <= 2:
        raise ValueError("expected an argument between one and two")
    v = (y-1)/(y+1)
    lo = 2*sum((v**j/j for j in range(1, 42, 2)), F(0))
    return lo, lo+2*v**43/(43*(1-v*v))


def log2_bounds(x: F) -> tuple[F, F]:
    if x <= 0:
        raise ValueError("expected a positive argument")
    j = x.numerator.bit_length()-x.denominator.bit_length()
    y = x/F(2)**j
    if y < 1:
        j -= 1
        y *= 2
    a, b = _near_log(y)
    c, d = _near_log(F(2))
    return j+a/d, j+b/c


def root_upper(tau: F) -> F:
    """A rational upper bound for 3**tau with denominator 10**12."""
    unit = 10**12
    if not 0 < tau < 1:
        raise ValueError("expected 0 < tau < 1")
    goal = 3**tau.numerator * unit**tau.denominator
    a, b = unit, 3*unit
    while b-a > 1:
        mid = (a+b)//2
        if mid**tau.denominator < goal:
            a = mid
        else:
            b = mid
    return F(b, unit)


def price(w: F, b: int = BLOCK) -> Price:
    """Round every probability up before taking the positive energy."""
    if w <= 0 or b < 1:
        raise ValueError("expected positive weight and width")
    table = []
    for j in range(b+1):
        x = UNIT*w**j/(1+w)**b
        table.append(-(-x.numerator//x.denominator))
    energy = cyclic_energy([table[j] for j in counts(b)])
    upper = log2_bounds(1+w)[1]+log2_bounds(F(energy, UNIT**4))[1]/(4*b)
    return Price(w, energy, upper)


def ceiling(x: F, places: int = 10) -> str:
    scale = 10**places
    n = -((-scale*x.numerator)//x.denominator)
    sign = "-" if n < 0 else ""
    return f"{sign}{abs(n)//scale}.{abs(n)%scale:0{places}d}"


def certificate(adaptive: bool) -> None:
    z = F(149504, 100000) if adaptive else F(148230, 100000)
    tau = F(15, 64) if adaptive else F(1, 4)
    first, second = price(z), price(z*root_upper(tau))
    b = first.log_upper
    m = max(b+tau, second.log_upper)
    if not adaptive:
        m = max(m, log2_bounds(1+z)[1])
    r = log2_bounds(z)[0]/log2_bounds(F(3))[1]
    print("adaptive" if adaptive else "short", f"b={BLOCK}, z={z}, tau={tau}")
    for row in (first, second):
        print(f"w={row.weight}, energy={row.energy}, log2 D <= {ceiling(row.log_upper)}")
    print(f"{'M_0' if adaptive else 'M'} <= {ceiling(m)}, log3 z >= {-F(ceiling(-r))}")
    if adaptive:
        slope = b-r-3*tau
        print(f"coefficient of q <= {ceiling(slope)}")
        if slope >= 0:
            raise ArithmeticError("the fourth piece is too expensive")
        bound = m-(1-2*DELTA)*r+DELTA*(3*tau+2*(F(1, 4)-tau))
        limit = F(15, 16)
    else:
        bound = F(4, 3)*(m-tau)-(F(4, 3)-2*DELTA)*r+3*DELTA*tau
        limit = F(469, 500)
        q = F(11, 32)
        clipped = m-r+q*(b-r-3*tau)+DELTA*((1+q)*r+3*tau/4)
        print(f"clipped exponent <= {ceiling(clipped)}, required < 15/16")
        if clipped >= F(15, 16):
            raise ArithmeticError("failed the clipped exponent comparison")
    print(f"exponent <= {ceiling(bound)}, required < {limit}")
    if bound >= limit:
        raise ArithmeticError("failed the strict exponent comparison")


if __name__ == "__main__":
    certificate(False)
    certificate(True)
