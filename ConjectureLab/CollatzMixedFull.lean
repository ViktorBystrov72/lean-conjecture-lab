module

public import ConjectureLab.CollatzMixedUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform lower bound for the full series on intervals

Passing from each truncated sum to the full series is one-sided.
For every coefficient below the limit, every sufficiently long
interval satisfies the logarithmic lower bound for the full
mean square.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem first_mean : mean 1 = 3/4 := by
  rw [mean,avg,show units 1 = {1,2} by unfold units; decide +kernel]
  norm_num [best,gain,first_cost.1,first_cost.2]

theorem coefficient_lower : 7/3200 ≤ coefficient := by
  have h := (summable_nat_add_iff 1).mpr corr_summable
  have a : corr 1 ≤ ∑' d, corr (d+1) := h.le_tsum 0 (fun _ _ => (corr_pos _).le)
  have b := corr_lower (by decide : 0 < 1)
  rw [first_mean] at b
  rw [coefficient]
  linarith only [a,b,limit_ge]

theorem full_window (n b m : ℕ) :
    window b m (sqSum n) ≤ window b m (fun y => total y ^ 2) := by
  refine window_mono b m fun y u => pow_le_pow_left₀ (section_pos _ _).le ?_ _
  rw [section_eq]
  exact (converges u).sum_le_tsum _ fun _ _ => (best_pos _ _).le

theorem full_lower {a : ℝ} (h : a < coefficient) :
    ∀ᶠ m : ℕ in atTop, ∀ b : ℕ, a*(m:ℝ)*(Nat.log 3 m : ℝ) <
      window b m (fun y => total y ^ 2) := by
  apply ((logarithmic_limit (sub_pos.mpr h)).and (eventually_ge_atTop 3)).mono
  intro m e b
  have z := (abs_lt.mp (e.1 b)).1
  have r : a < scaled (Nat.log 3 m) b m := by linarith only [z]
  have pm : 0 < m := by have := e.2; omega
  have pn := Nat.log_pos (by decide : 1 < 3) e.2
  rw [scaled,lt_div_iff₀ (by positivity),← mul_assoc] at r
  exact r.trans_le (full_window _ _ _)

theorem full_mean_square (B : ℕ → ℕ) :
    Tendsto (fun m => window (B m) m (fun y => total y ^ 2) / m) atTop atTop := by
  have a : (7/4000:ℝ) < coefficient :=
    (by norm_num : (7/4000:ℝ) < 7/3200).trans_le coefficient_lower
  have l : Tendsto (fun m => Nat.log 3 m) atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨3^k,fun _ h => Nat.le_log_of_pow_le (by decide) h⟩
  have p := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp l).const_mul_atTop
    (by norm_num : (0:ℝ) < 7/4000)
  refine tendsto_atTop_mono' _ ?_ p
  apply ((full_lower a).and (eventually_ge_atTop 1)).mono
  intro m e
  rw [le_div_iff₀ (by exact_mod_cast e.2 : 0 < (m:ℝ))]
  dsimp only [Function.comp_apply]
  rw [mul_right_comm]
  exact (e.1 (B m)).le

end
end MixedSlopes
end ConjectureLab.Collatz
