module

public import ConjectureLab.CollatzDyadicMinWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A shorter period estimate using the inverse time generating function
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem slot_price (k t : ℕ) :
    ((2^(k+1) / 2^(t+1) : ℕ) : ℝ) ≤ (5/2)^k * (2/5)^t := by
  rcases le_or_gt t k with l|l
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show t+i+1=i+(t+1) by omega,pow_add,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_right_comm,← mul_pow]
    norm_num
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ l)),Nat.cast_zero]
  positivity

theorem price_clock (h : 0 < d) (u : v ∈ units d) : Savings.cost d v ≤ clock d v := by
  have a := (code h u).reduce h
  rw [anchor_mod (mem_range.mp (mem_filter.mp u).1)] at a
  exact Savings.cost_le a.path

theorem price_window (h : 0 < d) (m k : ℕ) :
    ((window d m (2^(k+1))).card : ℝ) ≤ (5/2)^k * (2/3)^d + (units d).card := by
  have b : prices (2/5) d ≤ (2/3:ℝ)^d := by
    simpa only [show (2/5:ℝ)/(1-2/5) = 2/3 by norm_num] using
      prices_le (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num) h
  apply le_trans (Nat.cast_le.mpr (window_count h m (2^(k+1))))
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left b (by positivity)) le_rfl)
  rw [Nat.cast_sum,prices,mul_sum]
  have e : ((units d).card:ℝ) = ∑ _v ∈ units d, (1:ℝ) := by simp
  rw [e,← sum_add_distrib]
  refine sum_le_sum fun v u => ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add ((slot_price k _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (price_clock h u)) (by positivity))) le_rfl

end
end ConjectureLab.Collatz.DyadicMin
