module

public import ConjectureLab.CollatzParityClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A lower bound valid on the doublings of every start

Within each full interval of exponents a vanishing fraction can have
small error. This holds even for the orbit of one under doubling.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {n d j k t : ℕ}

def width (d : ℕ) := period (d-1)

def small (d t k n : ℕ) :=
  (range (width d)).filter fun i => defect d (2^(k+i)*n) < 2^t

theorem width_eq (hd : 0 < d) : 3*width d = 2*3^d := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [width,Nat.succ_sub_one,period,pow_succ]
  ring

theorem small_count (pn : 0 < n) (hd : 0 < d) (t k : ℕ) :
    (small d t k n).card ≤ t.choose d := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply binomial_bound (k := k) pn
  · intro i hi
    exact mem_range.mp (mem_filter.mp hi).1
  · intro i hi
    exact (mem_filter.mp hi).2

/-- This applies to every interval of exponents of the indicated
length, including the interval starting at zero. -/
theorem rare (pn : 0 < n) (hj : 0 < j) (k : ℕ) :
    2*25^j*(small (25*j) (41*j) k n).card ≤ 3*24^j*width (25*j) := by
  have hd : 0 < 25*j := by omega
  have m := (Nat.mul_le_mul_left (25^j) (small_count pn hd (41*j) k)).trans (tilt_41 j)
  rw [mul_assoc 2,mul_comm 3,mul_assoc (24^j),width_eq hd,mul_left_comm (24^j)]
  exact Nat.mul_le_mul_left _ m

private theorem margin (hj : 10 ≤ j) : 3*24^j < 2*25^j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_left (by decide) _)
    (Nat.pow_pos (by decide))

/-- An unbounded absolute error in the normalized height occurs on
every ray of positive starts. The exponent can be arbitrarily large. -/
theorem barrier (pn : 0 < n) (hj : 10 ≤ j) (k : ℕ) :
    ∃ i < width (25*j), 2^j * 3^(25*j) ≤ 2^(41*j) ∧
      3^(25*j)*rightmost (25*j) (2^(k+i)*n) + 2^(41*j) ≤
        orbit grow (25*j) (2^(k+i)*n) := by
  have high : 2^j * 3^(25*j) ≤ 2^(41*j) := by
    rw [pow_mul 3,pow_mul 2 41,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! bad
  have eq : small (25*j) (41*j) k n = range (width (25*j)) := by
    refine filter_eq_self.mpr fun i hi => ?_
    have low := bad i (mem_range.mp hi) high
    rw [defect_eq] at low
    omega
  have b := rare pn (by omega : 0 < j) k
  rw [eq,card_range] at b
  exact (Nat.mul_lt_mul_of_pos_right (margin hj) (period_pos _)).not_ge b

end
end Frontier
end ConjectureLab.Collatz
