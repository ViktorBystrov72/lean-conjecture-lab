module

public import ConjectureLab.CollatzProfileEquality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of unused inverse mass beyond any cutoff
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

/-- The sum of the largest slopes strictly beyond depth k. -/
def remainder (z k : ℕ) : ℝ := total z - 1 - part z k

theorem remainder_limit (u : ¬3 ∣ z) :
    Tendsto (remainder z) atTop (nhds 0) := by
  unfold remainder
  simpa only [sub_self] using ((part_limit u).const_sub (total z - 1))

theorem remainder_mono (z : ℕ) : Antitone (remainder z) :=
  fun _ _ l => sub_le_sub_left (part_mono z l) _

theorem remainder_nonneg (u : ¬3 ∣ z) (k : ℕ) : 0 ≤ remainder z k :=
  le_of_tendsto (remainder_limit u)
    ((eventually_ge_atTop k).mono fun _ l => remainder_mono z l)

theorem remainder_transport (u : ¬3 ∣ x) (p : Path t d x z) (r : ℕ) :
    remainder x r * gain t d ≤ remainder z (r+d) := by
  have v : ¬3 ∣ z := p.1 ▸ unit_orbit u _
  have s (y : ℕ) (b : ¬3 ∣ y) (a : ℕ) : Summable fun i : ℕ => best y (i+1+a) :=
    (summable_nat_add_iff 1 (f := fun i => best y (i+a))).mpr
      ((summable_nat_add_iff a).mpr (converges b))
  have h := ((s x u r).mul_right (gain t d)).tsum_le_tsum
    (fun i => by simpa only [← Nat.add_assoc] using transport u p (i+1+r)) (s z v (r+d))
  rw [(s x u r).tsum_mul_right,eq_sub_of_add_eq' (part_tail u r),
    eq_sub_of_add_eq' (part_tail v (r+d))] at h
  exact h

theorem low_mass (x t d k : ℕ) :
    part x (k-d) * gain t d ≤ k * gain t k := by
  rw [part,sum_mul]
  calc
    _ ≤ ∑ _ ∈ range (k-d), gain t k := by
      refine sum_le_sum fun i l => ?_
      have b : i < k-d := mem_range.mp l
      rw [best,← gain_add,gain,gain]
      exact div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega : i+1+d ≤ k))
        (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k d) (gain_pos _ _).le

theorem mass_cut (u : ¬3 ∣ x) (p : Path t d x z) (k : ℕ) :
    (total x - 1) * gain t d ≤ remainder z k + k * gain t k := by
  have h := (remainder_transport u p (k-d)).trans
    (remainder_mono z (by omega : k ≤ k-d+d))
  rw [remainder,sub_mul] at h
  linarith only [h,low_mass x t d k]

end
end ConjectureLab.Collatz.Histories
