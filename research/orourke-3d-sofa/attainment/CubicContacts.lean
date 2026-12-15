import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting-plane and covering estimates for a cubic gap

The two unit-normal charts for the opposing contact curves have
coordinates t and s.  The height is t-s, the base is (t+s)/2.
This file checks the powers, the estimate for a retained plane,
the support witness comparison and the last summation step in
CUBIC_CONTACTS.md and THIN_STRIPS.md.
-/

open Filter Topology

namespace OrourkeSofa.CubicContacts

/-- The powers from the support estimate, the trial estimate and
the three side lengths of the box.  The last two strict inequalities
give summable bounds after grouping the components by endpoint size. -/
theorem powers :
    let σ : ℚ := 2999/1000
    let S : ℚ := 2998/1000
    let l : ℚ := 1501/1000
    let k : ℚ := 2002/1000
    let j : ℚ := 3004/1000
    let p := 2*S
    let w := l+k+j-p
    let α : ℚ := 37/40
    1+2*(9995/10000) = σ ∧ S < σ ∧ σ < 3 ∧
    k+1 = 2*l ∧ 3 < k+1 ∧ 3 < j ∧ j < 2*k ∧
    0 < j-k ∧ j-k < l ∧ S*(j-k) < j ∧ j < σ*(j-k) ∧
    3 < l-1+σ ∧ 3 < l+σ/2 ∧ σ < 2*l ∧
    p = 5996/1000 ∧ w = 511/1000 ∧ 0 < w ∧ w < 1 ∧
    0 < α ∧ α < 1 ∧ p*(1-α) < 1-w ∧ α*w < 1-w := by
  norm_num

/-- The projection of a putative lost material point on the
transverse axis is bounded using the larger testing height. -/
theorem transverse {B d h L E : ℝ} (hp : 0 < h) (Lp : 0 < L)
    (depth : 0 ≤ d) (lost : d ≤ L*h*B)
    (extended : 2*L*h*B-d ≤ E) :
    0 ≤ B ∧ B ≤ E/(L*h) ∧ d ≤ E := by
  have pos := mul_pos Lp hp
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right (depth.trans lost) pos
  refine ⟨hb,(le_div_iff₀ pos).mpr ?_,?_⟩ <;> linarith

/-- A retained small-height point cannot lie appreciably below
the tested height r. The first estimate comes from t=x+h/2. -/
theorem height {t x h x₀ r E u : ℝ}
    (mid : t = x+h/2) (small : h ≤ r)
    (near : |t-(x₀+r/2)| ≤ E)
    (kept : u ≤ h) (graph : r-u ≤ |x-x₀|) :
    r-2*E ≤ h := by
  have bnd : |x-x₀| ≤ E+(r-h)/2 := by
    obtain ⟨a,b⟩ := abs_le.mp near
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Normal components of the trial point and of an old maximizing
point are compared after scaling the putative violating normal by ρ.
The tangent error has either sign. Only an upper bound on the
normal coefficient error is required. -/
theorem witness {v v₀ w w₀ q q₀ ρ N U T B d G A D E F : ℝ}
    (rho : 0 < ρ) (matchU : ρ*w=w₀)
    (np : N ≤ 0) (depth : -D ≤ N) (ap : 0 ≤ A)
    (normal : ρ*v-v₀ ≤ A) (tangent : |ρ*q-q₀| ≤ E)
    (dist : |T| ≤ F) (gain : G ≤ v₀*N-w₀*U+q₀*T)
    (trial : w₀*B-ρ*v*d < G-A*D-E*F) :
    w*B-v*d < v*N-w*U+q*T := by
  have prod : |(ρ*q-q₀)*T| ≤ E*F := by
    rw [abs_mul]
    exact mul_le_mul tangent dist (abs_nonneg _) ((abs_nonneg _).trans tangent)
  have lower : -A*D ≤ (ρ*v-v₀)*N := by
    nlinarith only [mul_le_mul_of_nonpos_right normal np, mul_le_mul_of_nonneg_left depth ap]
  apply lt_of_mul_lt_mul_left _ rho.le
  linarith only [trial, gain, lower, (abs_le.mp prod).1,
    congrArg (fun x => x*U) matchU, congrArg (fun x => x*B) matchU]

/-- A tail of dyadic charges, even with a linear factor from the
number of endpoint levels, cannot cover a fixed positive length.
One may bound all the geometric factors by their largest ratio r. -/
theorem no_cover {r C L : ℝ} (rp : 0 ≤ r) (rs : r < 1)
    (cp : 0 ≤ C) (pos : 0 < L)
    (cover : ∀ n : ℕ, ∃ s : Finset ℕ,
      L ≤ ∑ k ∈ s, C * ((↑(k+n) : ℝ)+1)*r^(k+n)) : False := by
  let f : ℕ → ℝ := fun m => C * ((m:ℝ)+1)*r^m
  have sum : Summable f := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg rp])
    have b := summable_geometric_of_lt_one rp rs
    simpa only [f, pow_one, add_mul, one_mul, mul_add, mul_assoc] using
      (a.add b).mul_left C
  have lb (n : ℕ) : L ≤ ∑' k : ℕ, f (k+n) := by
    obtain ⟨s, hs⟩ := cover n
    have tail : Summable (fun k : ℕ => f (k+n)) :=
      (summable_nat_add_iff n).mpr sum
    exact hs.trans (tail.sum_le_tsum s (fun k _ => by positivity))
  exact pos.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_sum_nat_add f) lb)

#print axioms powers
#print axioms transverse
#print axioms height
#print axioms witness
#print axioms no_cover

end OrourkeSofa.CubicContacts
