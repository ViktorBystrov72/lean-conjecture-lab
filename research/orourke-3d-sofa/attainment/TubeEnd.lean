import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tied gates at an end of a square tube

Finite inequalities in TUBE_END.md. The tube axis points into the body.
The letters r and s stand for the positive square roots of two and three.
The integration over the transverse unit square is a written argument.
-/

namespace OrourkeSofa.TubeEnd

/-- A point in the tube when both gate coefficients on the axis are nonnegative. -/
theorem forward (a b c f g h y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (unit : a^2+b^2+c^2=1) (hf : f ≤ 1) (hg : g ≤ 1) (hh : h ≤ 1)
    (axis : y = a*f+b*g+c*h) : y ≤ a+b+c ∧ (a+b+c)^2 ≤ 3 := by
  constructor
  · linarith only [axis, mul_le_mul_of_nonneg_left hf ha,
      mul_le_mul_of_nonneg_left hg hb, mul_le_mul_of_nonneg_left hh hc]
  · linarith only [unit, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

/-- For an outward gate coefficient, the two remaining coordinates
measure the displacement along the axis after a transverse offset. -/
theorem projection (a b c f g h F y d : ℝ) (hn : a^2+d^2=1)
    (axis : y = -a*f+b*g+c*h) (value : f=F-a*y) :
    b*g+c*h = a*F+d^2*y := by
  linarith only [axis, congrArg (fun z => a*z) value, congrArg (fun z => z*y) hn]

/-- The two square coordinates have combined support at most sqrt(2)*d. -/
theorem square (b c g h d r : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hr : 0 < r) (root : r^2=2) (norm : b^2+c^2=d^2)
    (hg : g ≤ 1) (hh : h ≤ 1) : b*g+c*h ≤ r*d := by
  have sum : b+c ≤ r*d := by
    by_contra! gt
    have cross := mul_pos (sub_pos.mpr gt) (show 0 < b+c+r*d by
      linarith only [gt,mul_nonneg hr.le hd])
    linarith only [cross,norm,sq_nonneg (b-c),congrArg (fun z => z*d^2) root]
  linarith only [sum, mul_le_mul_of_nonneg_left hg hb, mul_le_mul_of_nonneg_left hh hc]

/-- In a negative fiber two admissible axial coordinates project into a unit square. -/
theorem diameter (b c d r L : ℝ) (hd : 0 < d) (hr : 0 < r) (root : r^2=2)
    (norm : b^2+c^2=d^2) (bg : (b*L)^2 ≤ 1) (ch : (c*L)^2 ≤ 1) :
    d^2*L ≤ r*d := by
  have bound : d*L ≤ r := by
    by_contra! gt
    have prod := mul_pos (sub_pos.mpr gt) (show 0 < d*L+r by linarith only [gt,hr])
    linarith only [prod,root,bg,ch,congrArg (fun z => z*L^2) norm]
  linarith only [mul_le_mul_of_nonneg_left bound hd.le]

/-- A supporting point in the square controls the average of the positive part. -/
theorem mean (u m i d r : ℝ) (witness : 1 ≤ u) (support : u ≤ m+r*d/2)
    (average : m ≤ i) : 1-r*d/2 ≤ i := by
  linarith only [witness,support,average]

/-- The integrated loss on the positive fibers compensates for obliquity. -/
theorem mixed (a d r I V : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hr : 0 < r)
    (root : r^2=2) (unit : a^2+d^2=1) (meanI : 1-r*d/2 ≤ I)
    (fibers : d^2*V ≤ r*d-a*I) : V ≤ r := by
  have small : a+d ≤ r := by
    by_contra! gt
    have prod := mul_pos (sub_pos.mpr gt) (show 0 < a+d+r by linarith only [ha,hd,hr])
    linarith only [prod,root,unit,sq_nonneg (a-d)]
  have bound : 2*d*(1-d) ≤ a^2 := by
    linarith only [unit,sq_nonneg (1-d)]
  have loss : 2*d*(1-d) ≤ a*(r-d) := by
    linarith only [bound,mul_le_mul_of_nonneg_left small ha]
  have result : d^2*V ≤ d^2*r := by
    linarith only [fibers,mul_le_mul_of_nonneg_left meanI ha,
      mul_le_mul_of_nonneg_left loss hr.le,congrArg (fun z => z*a) root]
  exact le_of_mul_le_mul_left result (pow_pos hd 2)

/-- Two backward coefficients require both supporting witnesses. The
square center and the two offsets give three terms in the support sum. -/
theorem backward (a b c D d e r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (root : r^2=2) (hr : 0 < r) (norm : D^2=2-(a+b)^2)
    (df : d^2=1-a^2) (dg : e^2=1-b^2) (unit : a^2+b^2+c^2=1)
    (supports : 2*r ≤ D+d+e) : 1 ≤ 3*c^2 := by
  have lower : 8 ≤ (D+d+e)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr supports)
      (show 0 ≤ D+d+e+2*r by linarith only [hr,supports])
    linarith only [h,root]
  linarith only [lower, norm, df, dg, unit, mul_nonneg ha hb,
    sq_nonneg (D-d), sq_nonneg (D-e), sq_nonneg (d-e)]

/-- In the last case use the width of the full slab along a fiber. -/
theorem slab (c L : ℝ) (large : 1 ≤ 3*c^2) (width : (c*L)^2 ≤ 1) : L^2 ≤ 3 := by
  linarith only [width, mul_le_mul_of_nonneg_right large (sq_nonneg L)]

#print axioms forward
#print axioms projection
#print axioms square
#print axioms diameter
#print axioms mean
#print axioms mixed
#print axioms backward
#print axioms slab

end OrourkeSofa.TubeEnd
