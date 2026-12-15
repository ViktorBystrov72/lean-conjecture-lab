import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A change of outer supports and the two horizontal probes

Algebraic steps of OUTER_FLUX.md. The branch and wall slacks
are written before normalization. The proofs do not differentiate
a maximizing index in an envelope.
-/

namespace OrourkeSofa.OuterFlux

/-- Exact bookkeeping in the second row, with Δ = F − A.
The increment U denotes Δ' − Δ and z is the change in tilt. -/
theorem positions (F F' Δ U X Q l x h e z : ℝ) :
    let inner := X + x*Q + Δ + e*l
    let inner' := X + (x-h)*Q + (Δ+U) + (e+z)*l
    let plane := x*Q + e*l - F + Δ
    let plane' := (x-h)*Q + (e+z)*l - F' + (Δ+U)
    inner'-inner = -h*Q + z*l + U ∧
      plane'-plane = -h*Q + z*l + U - (F'-F) := by
  dsimp
  constructor <;> ring

/-- In the transition region the small support bound suffices.
Above it, the tilt correction must also pay the full horizontal cost. -/
theorem retain (JQ b C L u w : ℝ) (hw : 0 ≤ w) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (slow : u < 1 → JQ ≤ b)
    (tilt : 0 < u → C ≤ L)
    (fast : 1 ≤ u → JQ ≤ L-C) :
    0 ≤ w*(-JQ+b-C*u+L*u) := by
  apply mul_nonneg hw
  rcases hu.eq_or_lt with same | pos
  · subst u
    linarith only [slow (by norm_num)]
  rcases lt_or_ge u 1 with small | large
  · linarith only [slow small, mul_le_mul_of_nonneg_right (tilt pos) hu]
  · linarith only [fast large, hb, mul_nonneg (sub_nonneg.mpr (tilt pos)) (sub_nonneg.mpr large)]

/-- Estimate for an individual new affine expression. The old
expression lies below the old graph at either probe up to excesses
from the joins. B is the desired change at slope s, already scaled. -/
theorem probe (x s F Fp Fm p p' B h ep em : ℝ)
    (pe : 0 ≤ ep) (me : 0 ≤ em)
    (plus : F+h*s ≤ Fp) (minus : F-h*s ≤ Fm)
    (pplus : p+h*x ≤ Fp+ep) (pminus : p-h*x ≤ Fm+em)
    (error : p' ≤ p+B+h*|x-s|) :
    p'-F ≤ B + (Fp+Fm-2*F) + ep + em := by
  rcases le_total s x with a | a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at error
    linarith only [pplus, minus, error, me]
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at error
    linarith only [pminus, plus, error, pe]

/-- Version for the first outer graph. Half the old slack is
retained through the interpolation. -/
theorem gain (x s F Fp Fm p p' b h : ℝ)
    (plus : F+h*s ≤ Fp) (minus : F-h*s ≤ Fm)
    (pplus : p+h*x ≤ Fp) (pminus : p-h*x ≤ Fm)
    (error : p'-F ≤ (p-F)/2-b+(h/2)*|x-s|) :
    p'-F ≤ -b+(Fp+Fm-2*F)/2 := by
  rcases le_total s x with a | a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at error
    linarith only [pplus, minus, error]
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at error
    linarith only [pminus, plus, error]

/-- The variation of a product is controlled without any estimate
on the derivative of its faster factor. -/
theorem product (a b c d M N : ℝ) (ma : |a| ≤ M) (nd : |d| ≤ N) :
    |a*b-c*d| ≤ M*|b-d| + N*|a-c| := by
  rw [show a*b-c*d = a*(b-d)+d*(a-c) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ma (abs_nonneg _))
    (mul_le_mul_of_nonneg_right nd (abs_nonneg _))

/-- The choice δ = R² absorbs the two join losses and the
quadratic probe costs with no restriction on how small R is. -/
theorem scales (R δ T : ℝ) (tr : 0 < T) (nn : 0 ≤ R)
    (small : R ≤ T^2) (one : R ≤ 1) (time : δ = R^2) :
    R^3 = δ*R ∧ δ^2 ≤ δ*R ∧ (δ/T)^2 ≤ δ*R := by
  subst δ
  refine ⟨by ring, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left one (pow_nonneg nn 3)]
  · rw [div_pow, div_le_iff₀ (pow_pos tr 2)]
    linarith only [mul_le_mul_of_nonneg_left small (pow_nonneg nn 3)]

/-- At a variable height bound m the join cost still covers both
probe errors. This only needs R ≤ T²m². -/
theorem restricted (R δ T m : ℝ) (tr : 0 < T) (one : T ≤ 1)
    (nn : 0 ≤ R) (pos : 0 < m) (bound : R ≤ T^2*m^2)
    (time : δ*m = R^2) :
    R^3 = δ*R*m ∧ δ^2 ≤ δ*R*m ∧ (δ/T)^2 ≤ δ*R*m := by
  have join : R^3 = δ*R*m := by
    rw [show δ*R*m = δ*m*R by ring, time]
    ring
  have probe : δ^2 ≤ R^3*T^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos pos)
    rw [← mul_pow, time]
    linarith only [mul_le_mul_of_nonneg_left bound (pow_nonneg nn 3)]
  refine ⟨join, ?_, ?_⟩
  · rw [← join]
    exact probe.trans (mul_le_of_le_one_right (pow_nonneg nn 3)
      (pow_le_one₀ tr.le one))
  · rw [← join, div_pow, div_le_iff₀ (sq_pos_of_pos tr)]
    exact probe

#print axioms positions
#print axioms retain
#print axioms probe
#print axioms gain
#print axioms product
#print axioms scales
#print axioms restricted

end OrourkeSofa.OuterFlux
