import FrameRates
import Mathlib.Tactic.Linarith

/-!
# Returning to the old trace at small width margin

Scalar steps of SMALL_MARGIN.md. The rate uses the original
right-handed frame. At the upper gate both the height and
transverse normals are reversed.
-/

namespace OrourkeSofa.SmallMargin

open FrameRates

/-- Vary a at fixed (c,t). The height derivative is proportional
to the third row with the indicated negative sign. -/
theorem fixed_first (c t a x y z : ℝ) :
    scaledRate c t a (t+a*c) 0 0 1 c x y z =
      -widthSq c t * (-(t+a*c)*x+a*y+z) / widthSq a (t+a*c) := by
  have eq := transverse c t a 0 0 1 x y z
  dsimp only at eq
  rw [show 0+1*c+a*0 = c by ring] at eq
  rw [eq]
  simp only [zero_mul, sub_zero]
  unfold widthSq
  ring

/-- The stopped interval must end by the first curvature point.
Here J and K are the factors in the upper bounds on W and B. -/
theorem stop (W B L J K r u : ℝ) (pr : 0 < r) (pu : 0 < u) (j : 0 ≤ J)
    (contact : W ≤ J*B) (growth : B ≤ K*r*u) (large : J*K < L) :
    W < L*r*u := by
  have bound := mul_le_mul_of_nonneg_left growth j
  linarith only [bound, contact, mul_lt_mul_of_pos_right large (mul_pos pr pu)]

/-- For a positive tilt the possible increase of height depends on
an upper bound for the displacement along the transverse normal.
No lower bound on that displacement is needed. -/
theorem height (W C a b θ change rate : ℝ) (w : 0 ≤ W) (c : 0 ≤ C)
    (gap : 1 < b) (width : a ≤ 1+C*W)
    (s : 0 ≤ θ) (turn : θ ≤ C*W)
    (project : rate ≤ (a-b)+C*W) (increase : change ≤ θ*rate) :
    change ≤ 2*C^2*W^2 := by
  have r : rate ≤ 2*C*W := by linarith only [project, gap, width]
  linarith only [increase, mul_le_mul_of_nonneg_left r s,
    mul_le_mul_of_nonneg_right turn (show 0 ≤ 2*C*W by positivity)]

/-- The comparison slope may differ by just √(rh), much less than h. -/
theorem box (u h r l X q C : ℝ) (pos : 0 < u) (uh : u ≤ h)
    (pr : 0 < r) (rl : r ≤ l) (scale : l^2 = r*h)
    (cx : 0 ≤ C) (base : 0 ≤ X)
    (lost : -C*r*u ≤ -X-u*q)
    (other : -X-(u+l)*q ≤ C*r*h) :
    -2*C*l ≤ q ∧ q ≤ C*r ∧ X ≤ 3*C*h*l := by
  have lp := pr.trans_le rl
  have shift : l*(-q) ≤ 2*C*(r*h) := by
    linarith only [lost, other, mul_le_mul_of_nonneg_left uh (mul_nonneg cx pr.le)]
  rw [← scale] at shift
  have low : -2*C*l ≤ q := by
    apply le_of_mul_le_mul_left _ lp
    linarith only [shift]
  refine ⟨low, le_of_mul_le_mul_left ?_ pos, ?_⟩
  · linarith only [base, lost]
  · have rh : r*u ≤ l*h := mul_le_mul rl uh pos.le lp.le
    linarith only [lost, mul_le_mul_of_nonneg_left low pos.le,
      mul_le_mul_of_nonneg_left rh cx,
      mul_le_mul_of_nonneg_left uh (mul_nonneg cx lp.le)]

theorem projection_cost (r h l V C : ℝ) (scale : l^2 = r*h)
    (estimate : V ≤ C*l*(h*l)*(r*h)^2) :
    V ≤ C*h^4*r^3 := by
  calc
    V ≤ C*l*(h*l)*(r*h)^2 := estimate
    _ = C*h*l^2*(r*h)^2 := by ring
    _ = C*h^4*r^3 := by rw [scale]; ring

/-- The mean over an interval of length r suffices to bound the
mean over a chord of arbitrary length. The input is the square
estimate from Cauchy-Schwarz. -/
theorem mean (r a b C : ℝ) (pr : 0 < r) (pc : 0 ≤ C)
    (small : a ≤ C*r) (error : r*(b-a)^2 ≤ C^2*r^3) :
    b ≤ 2*C*r := by
  have sq : (b-a)^2 ≤ (C*r)^2 := by
    apply le_of_mul_le_mul_left _ pr
    linarith only [error]
  have aux : b-a ≤ C*r := by
    by_contra! bad
    have : 0 < (b-a-C*r)*(b-a+C*r) :=
      mul_pos (by linarith only [bad])
        (by linarith only [bad, mul_nonneg pc pr.le])
    linarith only [this, sq]
  linarith only [aux, small]

#print axioms fixed_first
#print axioms stop
#print axioms height
#print axioms box
#print axioms projection_cost
#print axioms mean

end OrourkeSofa.SmallMargin
