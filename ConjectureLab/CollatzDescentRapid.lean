module

public import ConjectureLab.CollatzDescentExitScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The early contribution is negligible on the critical scale

The ternary length controls both the number of dyadic blocks
and the largest possible least start. The resulting linear
factor times a geometric sequence tends to zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def early (n : ℕ) : ℝ := 21 * ((n:ℝ)+1) * (scale/3)^n

theorem rapid_bound (B : ℕ) : (Flux.least B:ℝ)^saving * rapid B ≤ early (digits B) := by
  have a : (Nat.log 2 B:ℝ)+1 ≤ 2*((digits B:ℝ)+1) := by exact_mod_cast bit_bound B
  have b : (3:ℝ)^digits B ≤ (B:ℝ)+1 := by exact_mod_cast height_low B
  have u : rapid B ≤ 7*((digits B:ℝ)+1) / 3^digits B := by
    rw [rapid]
    exact div_le_div₀ (by positivity) (by linarith only [a,Nat.cast_nonneg (α := ℝ) (digits B)])
      (by positivity) b
  have p := scale_pos
  have w : scale^(digits B+1) ≤ scale^digits B * 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left scale_lt.le (by positivity)
  refine (mul_le_mul ((least_scale B).trans w) u (rapid_nonneg B) (by positivity)).trans_eq ?_
  rw [early,div_pow]
  ring

theorem early_limit : Tendsto early atTop (nhds 0) := by
  have a := div_nonneg scale_pos.le (by norm_num : (0:ℝ) ≤ 3)
  have b := (div_lt_one (by norm_num : (0:ℝ)<3)).mpr scale_lt
  have h := ((tendsto_self_mul_const_pow_of_lt_one a b).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one a b)).const_mul 21
  unfold early
  simpa only [add_mul,mul_assoc,one_mul,add_zero,mul_zero] using h

theorem digits_limit : Tendsto digits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (3^k)] with B h
  exact Nat.le_log_of_pow_le (by decide) (h.trans (Nat.le_succ _))

theorem rapid_limit :
    Tendsto (fun B => (Flux.least B:ℝ)^saving * rapid B) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (early_limit.comp digits_limit)
    (fun B => mul_nonneg (by positivity) (rapid_nonneg B)) rapid_bound

end
end Descent
end ConjectureLab.Collatz
