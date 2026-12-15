module

public import ConjectureLab.CollatzDualDisagreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invert the rational rank formula through the selected index
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Mismatch RecordSteps

theorem plateau (x a : ℕ) (l : 0 < baseline x w a) :
    rank (baseline x w a) ≤ Nat.log 3 x+rank w+a ∧
      Nat.log 3 x+rank w+a < rank (baseline x w a+1) := by
  exact ⟨le_of_not_gt fun h => (lt_irrefl _) ((baseline_lt x a l).mpr h),
    (baseline_lt x a (by omega)).mp (Nat.lt_succ_self _)⟩

def forecast (p u x w d : ℕ) := ((Nat.log 3 x+w*u/p+d+1)*p-1)/u

theorem formula (h : Neighbor p u q v) (f : Frame n p x w j k)
    (l : d ≤ index x j) : forecast p u x w d = baseline x w d := by
  have r := h.pos.trans h.short
  have z := f.time
  have ww := f.shift
  have b : 0 < baseline x w d ∧ baseline x w d ≤ w+j := by
    rcases l.eq_or_lt with rfl|a
    · rw [predicted f]
      omega
    obtain ⟨s,t⟩ := earlier f a
    omega
  obtain ⟨g,c⟩ := plateau x d b.1
  rw [rank_formula h (by omega : w ≤ p),rank_formula h (by omega)] at g c
  have left := (Nat.div_lt_iff_lt_mul r).mp (Nat.lt_succ_of_le g)
  have right := (Nat.le_div_iff_mul_le r).mp c
  simp only [Nat.succ_eq_add_one] at left right
  unfold forecast
  apply Nat.div_eq_of_lt_le <;> omega

theorem forecast_first (h : Neighbor p u q v) (f : Frame n p x w j k) :
    IsLeast {d | forecast p u x w d < w+position x d} (index x j) := by
  refine ⟨?_,fun d l => le_of_not_gt fun a => ?_⟩
  · change forecast p u x w _ < _
    rw [formula h f le_rfl]
    exact (first f).1
  change forecast p u x w d < _ at l
  rw [formula h f a.le,(earlier f a).2] at l
  exact (lt_irrefl _) l

end
end ConjectureLab.Collatz.BinaryReadings
