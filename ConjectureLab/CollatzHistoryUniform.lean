module

public import ConjectureLab.CollatzHistoryTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform loss of dependence on the far end of an inverse path
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem gain_decay (d : ℕ) : Tendsto (fun t => gain t d) atTop (nhds 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul ((3:ℝ)^d)
  simpa only [gain,one_div,inv_pow,← div_eq_mul_inv,mul_zero] using h

/-- The estimate also holds at periodic targets. It has no lower bound on the
odd count and needs no upper bound on the starting integer. -/
theorem uniform_tail (v : ¬3 ∣ z) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ t in atTop, ∀ d x, ¬3 ∣ x → Path t d x z →
      (total x - 1) * gain t d < ε := by
  obtain ⟨k,h⟩ := ((remainder_limit v).eventually (gt_mem_nhds (half_pos l))).exists
  have a := (gain_decay k).const_mul (k:ℝ)
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (half_pos l))] with t b d x u p
  exact (mass_cut u p k).trans_lt ((add_lt_add h b).trans_eq (add_halves _))

theorem uniform_width (v : ¬3 ∣ z) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ t in atTop, ∀ d x, ¬3 ∣ x → Path t d x z →
      gain t d * ceiling x < ε := by
  filter_upwards [uniform_tail v l] with t h d x u p
  linarith only [mul_le_mul_of_nonneg_right (ceiling_mass u) (gain_pos t d).le,h d x u p,l]

theorem uniform_gain (v : ¬3 ∣ z) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ t in atTop, ∀ d x, ¬3 ∣ x → Path t d x z → gain t d < ε := by
  filter_upwards [uniform_width v (show 0 < ε/16 by positivity)] with t h d x u p
  linarith only [mul_le_mul_of_nonneg_left (Increments.lower u) (gain_pos t d).le,h d x u p]

end
end ConjectureLab.Collatz.Histories
