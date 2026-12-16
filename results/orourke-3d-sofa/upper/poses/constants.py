"""Check the rational comparisons in the longitudinal-section bound for K4."""

from fractions import Fraction as F

target = F(273, 100)
radial_ratio = F(21, 100)
C = F(143, 100)
P = F(43, 40)
rho = F(177, 250)
lower_s = F(59, 50)

# The critical two-tube bound is below target at r=21/100.
assert 16 * (2 + radial_ratio**2)**2 * (1 - radial_ratio/3)**2 < (
    target**4 * (1 + radial_ratio**2))
assert C**2 > 2 + radial_ratio**2
assert 1 - 1/target**2 > 1/P**2
assert 2*rho**2 > 1
assert 0 < P < lower_s < C and C**2 < 2*P**2

upper_radical = F(118, 125)
lower_radical = F(243, 500)
assert C**2 - P**2 < upper_radical**2
assert lower_radical**2 < lower_s**2 - P**2
majorant = C + lower_s + rho * (
    P*(upper_radical - lower_radical) - (C**2 - lower_s**2)/2)
assert majorant == F(6818997, 2500000)
assert majorant < target
print(f"Conditional volume upper bound {majorant}; contradiction threshold {target}.")
