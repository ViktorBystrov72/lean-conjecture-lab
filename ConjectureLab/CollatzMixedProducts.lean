module

public import ConjectureLab.CollatzMixedPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exponential decay with the difference of depths

Two largest slopes at the same target have a mixed second
moment bounded uniformly in the smaller positive index. The
estimate depends only on the difference of the indices.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def pair (i d : ℕ) := expect (d+i) fun y => best y i * best y (d+i)

def decay : ℝ := (99/100)^2

theorem decay_pos : 0 < decay := by norm_num [decay]

theorem decay_lt : decay < 1 := by norm_num [decay]

theorem pair_zero (i : ℕ) : pair i 0 = square i := by
  simp only [pair,Nat.zero_add,expect,square,pow_two]

theorem pair_nonneg (i d : ℕ) : 0 ≤ pair i d :=
  expect_nonneg _ fun _ => mul_nonneg (best_pos _ _).le (best_pos _ _).le

theorem pair_period (pi : 0 < i) (le : d+i ≤ n) :
    expect n (fun y => best y i * best y (d+i)) = pair i d := by
  apply Reads.same (show 0 < d+i by omega) _ le
  intro x y u v h
  dsimp only
  rw [same_depth (Nat.le_add_left i d) u v h,same_depth le_rfl u v h]

theorem split_product {a b c : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    c*(a*b) ≤ c^3*a^2 + Real.sqrt a * rootWeight b := by
  have h := mul_le_mul_of_nonneg_left (split_mean pb (mul_pos pc (Real.sqrt_pos.2 pa)))
    (Real.sqrt_nonneg a)
  rw [show Real.sqrt a * (c * Real.sqrt a * b) = c*(a*b) by
    rw [mul_assoc c,mul_left_comm,← mul_assoc (Real.sqrt a),Real.mul_self_sqrt pa.le],
    mul_add,show Real.sqrt a * (c * Real.sqrt a) ^ 3 = c^3*a^2 by
      calc
        _ = c^3*(Real.sqrt a ^ 2)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt pa.le]] at h
  exact h

theorem pair_ineq (pi : 0 < i) (d : ℕ) {c : ℝ} (pc : 0 < c) :
    c * pair i d ≤ c^3 * square i + fraction i d := by
  have h := expect_le (d+i) (fun y => split_product (best_pos y i) (best_pos y (d+i)) pc)
  rw [expect_scale,expect_add,expect_scale,slope_square pi (Nat.le_add_left i d)] at h
  exact h

theorem pair_bound (pi : 0 < i) (d : ℕ) : pair i d ≤ 23*decay^d := by
  rcases Nat.eq_zero_or_pos d with rfl | pd
  · rw [pair_zero,pow_zero,mul_one]
    exact (square_le pi).trans (by norm_num)
  let c := (99/100:ℝ)^d
  have pc : 0 < c := by unfold c; positivity
  have b : (24/25:ℝ)^d ≤ c^3 := by
    rw [show c^3 = ((99/100:ℝ)^3)^d by unfold c; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  apply (mul_le_mul_iff_right₀ pc).mp
  rw [show decay^d = c^2 by unfold decay c; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
  linarith only [pair_ineq pi d pc,fraction_le pi pd,b,
    mul_le_mul_of_nonneg_left (square_le pi) (pow_pos pc 3).le]

end
end MixedSlopes
end ConjectureLab.Collatz
