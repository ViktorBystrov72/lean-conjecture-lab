import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Scalar estimates for selecting and comparing cuts

The signed coordinate x means −v in ANGULAR_CUTS.md and
the positive magnitude u in CURVATURE_CUTS.md.
-/

namespace OrourkeSofa.CutBounds

theorem coordinates (K L x d : ℝ) :
    let P := x-K*d
    let Q := d-L*x
    P + K*Q = (1-K*L)*x ∧ Q + L*P = (1-K*L)*d := by
  dsimp
  constructor <;> ring

/-- At the oblique cut every retained old copy is on the required
side of the selected slope. -/
theorem retained (K G L P Q P₀ Q₀ x s : ℝ)
    (k : 0 ≤ K) (small : K*G ≤ 1) (inv : K*L < 1)
    (level : P ≤ P₀) (value : Q-Q₀ ≤ G*(P₀-P))
    (r : P + K*Q = (1-K*L)*x)
    (r₀ : P₀ + K*Q₀ = (1-K*L)*s) : x ≤ s := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr inv)
  linarith only [r, r₀, mul_le_mul_of_nonneg_left value k,
    mul_le_mul_of_nonneg_right small (sub_nonneg.mpr level)]

/-- A Lipschitz estimate from the selected abscissa also applies
to every pose of a level cut with the corresponding x. -/
theorem level_gap (K G P Q P₀ Q₀ : ℝ)
    (k : 0 ≤ K) (small : K*G < 1)
    (eq : P + K*Q = P₀ + K*Q₀)
    (value : Q-Q₀ ≤ G*|P-P₀|) : Q ≤ Q₀ := by
  by_contra! bad
  have pos := sub_pos.mpr bad
  have e : P-P₀ = -(K*(Q-Q₀)) := by linarith
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg k pos.le)] at value
  linarith only [value, mul_lt_mul_of_pos_right small pos]

/-- K here is the full factor K₁ h or K h² in the abscissa.
The lower bound on J drops the nonnegative part from the gap. -/
theorem comparison (K L G ρ U J : ℝ)
    (k : 0 < K) (l : 0 ≤ L) (r : 0 < ρ)
    (small : K*G ≤ 1/2) (inv : K*L < 1)
    (p : ρ ≤ U-K*J) (q : L*U-G*ρ ≤ J) :
    ρ/2 ≤ U ∧ K*|J| ≤ U := by
  have left : ρ/2 ≤ (1-K*L)*U := by
    linarith only [p, mul_le_mul_of_nonneg_left q k.le,
      mul_le_mul_of_nonneg_right small r.le]
  have u : 0 < U := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) left)
    (sub_pos.mpr inv).le
  have a : ρ/2 ≤ U := by linarith only [left, mul_nonneg (mul_nonneg k.le l) u.le]
  refine ⟨a, ?_⟩
  rw [← abs_of_pos k, ← abs_mul, abs_le]
  constructor
  · linarith only [a, mul_le_mul_of_nonneg_left q k.le,
      mul_le_mul_of_nonneg_right small r.le, mul_nonneg (mul_nonneg k.le l) u.le]
  · linarith only [p, r]

/-- The two endpoints of the possible loss have different slack
bounds when only a short fraction of the chord is used. -/
theorem slacks (a b t E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (w : 0 < t) (endlt : t < 1)
    (loss : (1-t)*a+t*b < t*(1-t)*E) :
    a < t*E ∧ b < (1-t)*E := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (sub_pos.mpr endlt).le
    linarith only [loss, mul_nonneg w.le hb]
  · apply lt_of_mul_lt_mul_left _ w.le
    linarith only [loss, mul_nonneg (sub_pos.mpr endlt).le ha]

theorem incompatible_volumes (r T c C gain loss : ℝ)
    (pr : 0 < r) (small : C*(r+T^3+T^2) < c)
    (patch : c*r^3 ≤ gain) (cuts : loss ≤ C*(r^4+(T*r)^3+(T*r)^2*r))
    (maximal : gain ≤ loss) : False := by
  linarith only [patch, cuts, maximal, mul_lt_mul_of_pos_right small (pow_pos pr 3)]

#print axioms coordinates
#print axioms retained
#print axioms level_gap
#print axioms comparison
#print axioms slacks
#print axioms incompatible_volumes

end OrourkeSofa.CutBounds
