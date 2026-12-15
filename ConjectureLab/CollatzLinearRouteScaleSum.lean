module

public import ConjectureLab.CollatzLinearRouteInjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the packet weights at a given read length
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def ceiling (h : ℕ) := 257*rebate*(14/15:ℝ)^h

theorem ceiling_sum (k : ℕ) : (∑ h ∈ range k, ceiling h) ≤ 1 := by
  have v : (∑ h ∈ range k, (14/15:ℝ)^h) ≤ 15 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ',pow_zero]
      simp only [pow_succ,← sum_mul]
      linarith
  unfold ceiling
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left v (mul_nonneg (by norm_num) constants.2.2.2.1.le)).trans
  norm_num [rebate]

variable {F : ℕ → ℝ}

theorem letter_sum (g : x ∈ active b n) (q : 0 ≤ F x) (l : v.length=h)
    (k : ℕ) (e : List ℤ) :
    (∑ j ∈ lengths k h, 𝔼 u ∈ flips j, chargeFor n h F v j u x e) ≤
      gain^h * (257*(3/4:ℝ)^h * (rebate * weight^marks e) * F x) := by
  have a := gain_pos
  have z := constants.2.2.1
  have o := constants.2.2.2.1
  simp only [chargeFor,← mul_expect,← expect_mul,← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_sum g l k e) (by positivity)) q) (by positivity)

theorem alphabet_sum (g : x ∈ active b n) (q : 0 ≤ F x) (l : v.length=h) (k : ℕ) :
    (∑ j ∈ lengths k h, 𝔼 u ∈ flips j,
      ∑ e ∈ words alphabet h, chargeFor n h F v j u x e) ≤ ceiling h * F x := by
  have a := gain_pos
  have z := constants.2.2.1
  have o := constants.2.2.2.1
  simp only [expect_sum_comm]
  rw [sum_comm]
  apply (sum_le_sum (fun e _ => letter_sum g q l k e)).trans
  rw [← mul_sum,← sum_mul,← mul_sum,← mul_sum]
  have p : gain * (3/4) * (1+2^166*weight) ≤ 14/15 := by norm_num [gain,weight]
  calc
    _ ≤ gain^h * (257*(3/4:ℝ)^h * (rebate * (1+2^166*weight)^h) * F x) := by
      gcongr
      exact weighted_words z.le _
    _ = 257*rebate*(gain*(3/4)*(1+2^166*weight))^h * F x := by simp only [mul_pow]; ring
    _ ≤ ceiling h * F x := by
      unfold ceiling
      gcongr

end
end ConjectureLab.Collatz.LinearRoute
