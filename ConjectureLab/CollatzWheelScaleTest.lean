module

public import ConjectureLab.CollatzWheelSignature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing the cut differences by rational powers

For two cuts j and i compare R^k with (R end_j/end_i)^n.
The two comparisons select consecutive integers around the
scaled difference. Prescribing parity selects at most one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w d : ℕ} {j i : Slot}

def ratio (j i : Slot) : ℚ := radix * stop (word j) / stop (word i)

theorem stop_pos (j : Slot) : 0 < stop (word j) := by
  obtain ⟨_,_,_,l,v,_⟩ := tiles _ (List.get_mem words j)
  exact zero_lt_one.trans (l.trans_lt v)

theorem ratio_pos (j i : Slot) : 0 < ratio j i :=
  div_pos (mul_pos radix_pos (stop_pos j)) (stop_pos i)

theorem ratio_log (j i : Slot) :
    Real.log (ratio j i:ℝ) = (1+edge j-edge i)*width := by
  have a : (0:ℝ)<radix := by exact_mod_cast radix_pos
  have b : (0:ℝ)<stop (word j) := by exact_mod_cast stop_pos j
  have c : (0:ℝ)<stop (word i) := by exact_mod_cast stop_pos i
  rw [ratio,edge,edge]
  push_cast
  rw [Real.log_div (by positivity) c.ne', Real.log_mul a.ne' b.ne',sub_mul,add_mul,one_mul,
    div_mul_cancel₀ _ width_pos.ne',div_mul_cancel₀ _ width_pos.ne']
  rfl

theorem rational_test (j i : Slot) (n d : ℕ) :
    ratio j i^n ≤ radix^d ∧ radix^d < ratio j i^n*radix^2 ↔
      n*(1+edge j-edge i) ≤ (d:ℝ) ∧ (d:ℝ) < n*(1+edge j-edge i)+2 := by
  have a : (0:ℝ)<radix := by exact_mod_cast radix_pos
  have b : (0:ℝ)<ratio j i := by exact_mod_cast ratio_pos j i
  have h : ratio j i^n ≤ radix^d ∧ radix^d < ratio j i^n*radix^2 ↔
      (ratio j i:ℝ)^n ≤ (radix:ℝ)^d ∧ (radix:ℝ)^d < (ratio j i:ℝ)^n*(radix:ℝ)^2 := by
    norm_cast
  rw [h,← Real.log_le_log_iff (by positivity) (by positivity),
    ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,ratio_log]
  rw [← mul_assoc,show Real.log (radix:ℝ)=width by rfl,← add_mul,
    mul_le_mul_iff_left₀ width_pos,mul_lt_mul_iff_left₀ width_pos]
  norm_num

def parityAt (k : Signature) (n : ℕ) (i : Slot) : ℕ :=
  if h : i.val < 8 then (k.2 ⟨i.val,h⟩).val else n%2

def check (k : Signature) (n : ℕ) (j : Slot) (d : ℕ) : Bool :=
  decide ((d+parityAt k n k.1)%2 = (n+parityAt k n j)%2 ∧
    ratio j k.1^n ≤ radix^d ∧ radix^d < ratio j k.1^n*radix^2)

theorem check_iff (k : Signature) (n : ℕ) (j : Slot) (d : ℕ) :
    check k n j d = true ↔ (d+parityAt k n k.1)%2 = (n+parityAt k n j)%2 ∧
    n*(1+edge j-edge k.1) ≤ (d:ℝ) ∧ (d:ℝ) < n*(1+edge j-edge k.1)+2 := by
  rw [check,decide_eq_true_eq,rational_test]

theorem check_unique {k : Signature} {e : ℕ} (a : check k n j d) (b : check k n j e) : d=e := by
  obtain ⟨f,l,u⟩ := (check_iff ..).mp a
  obtain ⟨g,r,t⟩ := (check_iff ..).mp b
  have h : d < e+2 := by exact_mod_cast (show (d:ℝ) < e+2 by linarith only [r,u])
  have z : e < d+2 := by exact_mod_cast (show (e:ℝ) < d+2 by linarith only [l,t])
  omega

end
end RecordWheel
end ConjectureLab.Collatz
