module

public import ConjectureLab.CollatzRecordStepFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds in terms of the record step

Apply the two-logarithm estimates to the difference of successive
records. This controls the new denominator even when its own
positive gap is too small to give a useful direct bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordSteps

noncomputable section

open Periods Filter
open Markers (Record Near)

variable {p u q v r w n m j i k l x y : ℕ}

theorem Neighbor.product (h : Neighbor p u q v) :
    p * |gap (p-q) (u-v)| < 2 := by
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p-q)) (RecordSteps.good h.recd).le
  linarith only [pos,h.split,log_upper]

theorem Neighbor.bound (h : Neighbor p u q v) {c : ℝ}
    (one : 1 ≤ c * |gap (p-q) (u-v)|) : (p:ℝ) < 2*c := by
  apply lt_of_mul_lt_mul_right _ (abs_nonneg (gap (p-q) (u-v)))
  linarith only [one,h.product]

theorem Neighbor.universal (h : Neighbor p u q v) : p < 32*(p-q)^15 := by
  have e := h.bound (c:=16*((p-q:ℕ):ℝ)^15)
    (LogTwoThree.uniform_bound (Nat.sub_pos_of_lt h.short) (u-v))
  rw [← mul_assoc] at e
  norm_num at e
  exact_mod_cast e

theorem Neighbor.finite (h : Neighbor p u q v) (hi : p-q < 2^2049) :
    p^2 < 1024*(p-q)^3 := by
  have e := LogTwoThree.finite_bound (Nat.sub_pos_of_lt h.short) hi (u-v)
  change 1 ≤ 256*((p-q:ℕ):ℝ)^3 * |gap (p-q) (u-v)|^2 at e
  have b := pow_lt_pow_left₀ h.product (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow] at b
  have t : (p:ℝ)^2 < 1024*((p-q:ℕ):ℝ)^3 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg |gap (p-q) (u-v)|)
    linarith only [b,e]
  exact_mod_cast t

theorem Neighbor.minimum_power (h : Neighbor p u q v) (a : Markers.Band p u m) :
    p < 32*(3*(m+1))^15 :=
  h.universal.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show p-q ≤ 3*(m+1) by have := h.minimum a; omega) _))

theorem First.period (f : First n p u) : p < 32*(2*(3*n+1))^15 := by
  obtain ⟨q,v,h⟩ := f.neighbor
  exact h.universal.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (f.width h).le _))

theorem First.finite (f : First n p u) (hi : 3*n+1 ≤ 2^2048) :
    p^2 < 1024*(2*(3*n+1))^3 := by
  obtain ⟨q,v,h⟩ := f.neighbor
  have r := f.width h
  have b : p-q < 2^2049 := by
    rw [show 2049=2048+1 by rfl,pow_succ,Nat.mul_comm (2^2048)]
    exact r.trans_le (Nat.mul_le_mul_left _ hi)
  exact (h.finite b).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le _))

end
end RecordSteps
end ConjectureLab.Collatz
