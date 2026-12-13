module

public import ConjectureLab.CollatzRecordStepPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separating a long first record from a small positive gap

At the first record for n, either the previous error bounds the
current cap directly or the improvement itself bounds the length.
Only one of the two estimates costs a two-logarithm bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem First.dichotomy (f : First n p u) :
    Markers.cap p u ≤ p*(3*n+1) ∨ p < 4*(3*n+1) := by
  by_cases l : 1 ≤ 2*(3*(n:ℝ)+1)*gap p u
  · left
    have e := Markers.gap_log f.recd.gap
    change |gap p u| * (3:ℝ)^u ≤ Markers.gap p u at e
    rw [abs_of_pos (good f.recd)] at e
    have low := mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ) ≤ 3^u)
    rw [one_mul,mul_assoc] at low
    have h : 3^u ≤ 2*(3*n+1)*Markers.gap p u := by
      exact_mod_cast low.trans (mul_le_mul_of_nonneg_left e (by positivity))
    have b : Markers.gap p u+3^u = 2^p := Nat.sub_add_cancel f.recd.gap.le
    have c : 2^p ≤ 3*(3*n+1)*Markers.gap p u := by
      nlinarith only [h,b,Nat.zero_le (n*Markers.gap p u)]
    apply Nat.le_of_mul_le_mul_right _
      (show 0 < 3*Markers.gap p u from Nat.mul_pos (by decide) (Nat.sub_pos_of_lt f.recd.gap))
    refine (Nat.div_mul_le_self _ _).trans ?_
    exact (Nat.mul_le_mul (Markers.binary_longer f.recd.gap).le c).trans_eq (by ring)
  · right
    obtain ⟨q,v,h⟩ := f.neighbor
    have e : 1 ≤ 2*(3*(n:ℝ)+1)*|gap (p-q) (u-v)| := by
      rw [h.opposite]
      linarith only [f.previous_miss h,lt_of_not_ge l]
    exact_mod_cast (by linarith only [h.bound e] : (p:ℝ) < 4*(3*n+1))

theorem First.cap (f : First n p u) : Markers.cap p u ≤ 6*(4*(3*n+1))^16 := by
  rcases f.dichotomy with a|b
  · apply a.trans
    have t := Nat.mul_le_mul_right (3*n+1) f.period.le
    refine t.trans ?_
    rw [mul_pow 2,mul_pow 4]
    nlinarith only [Nat.zero_le ((3*n+1)^16)]
  · exact (Markers.cap_bound f.recd.gap).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _))

theorem First.finite_cap (f : First n p u) (hi : 3*n+1 ≤ 2^2047) :
    (Markers.cap p u)^2 ≤ 33*(4*(3*n+1))^5 := by
  rcases f.dichotomy with a|b
  · have t := f.finite (hi.trans (by decide +kernel))
    apply (Nat.pow_le_pow_left a 2).trans
    rw [mul_pow]
    refine (Nat.mul_le_mul_right _ t.le).trans ?_
    rw [mul_pow 2,mul_pow 4]
    nlinarith only [Nat.zero_le ((3*n+1)^5)]
  · have lt : p < 2^2049 := b.trans_le
      ((Nat.mul_le_mul_left _ hi).trans (by decide +kernel))
    exact (Markers.finite_cap f.recd.gap lt).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b.le _))

end
end RecordSteps
end ConjectureLab.Collatz
