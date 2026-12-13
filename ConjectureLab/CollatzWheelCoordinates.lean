module

public import ConjectureLab.CollatzReturnDetection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Right endpoints of ternary visits

Use x+1 in place of x so that every optional deletion still has
nonnegative drift. This puts phases in (0,1]. The potential gives
both the real coordinate and an integer congruence for the time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


def right (x : ℕ) : ℝ := (factor (symbol x):ℝ)*((x:ℝ)+1)/3^depth x

def theta (x : ℕ) : ℝ := Real.log (right x) / width

variable {x a : ℕ} {i : Slot}

theorem at_mark (h : Mark x i a) :
    right x = (factor (word i):ℝ)*((x:ℝ)+1)/3^a ∧ position x = index i := by
  have m : word i ∈ words := List.get_mem words i
  have table : ∀ j : Slot, place (word j) = index j := by decide +kernel
  unfold right position
  rw [symbol_eq m (show x/3^a=word i from h),depth_eq m h,table]
  exact ⟨rfl,rfl⟩

theorem ends (h : Mark x i a) :
    (start (word i):ℝ) < right x ∧ right x ≤ (stop (word i):ℝ) := by
  rw [(at_mark h).1,start,stop]
  push_cast
  rw [lt_div_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_assoc,mul_assoc _ (_+1)]
  have pos : (0:ℝ) < factor (word i) := by
    exact_mod_cast (tiles _ (List.get_mem words i)).1
  have l : (3:ℝ)^a*word i < x+1 := by exact_mod_cast Nat.lt_succ_of_le h.range.1
  have u : (x:ℝ)+1 ≤ 3^a*(word i+1) := by exact_mod_cast h.range.2
  rw [mul_comm ((3:ℝ)^a)] at l u
  exact ⟨mul_lt_mul_of_pos_left l pos,mul_le_mul_of_nonneg_left u pos.le⟩

theorem bounds (h : Visit x) : 0 < theta x ∧ theta x ≤ 1 := by
  obtain ⟨i,a,m⟩ := visit_mark.mp h
  obtain ⟨_,_,_,l,_,u,_⟩ := tiles _ (List.get_mem words i)
  have low : 1 < right x := (show (1:ℝ) ≤ start (word i) by exact_mod_cast l).trans_lt (ends m).1
  have high : right x ≤ (radix:ℝ) :=
    (ends m).2.trans (show (stop (word i):ℝ) ≤ radix by exact_mod_cast u)
  exact ⟨div_pos (Real.log_pos low) width_pos,
    (div_le_one width_pos).mpr (Real.log_le_log (zero_lt_one.trans low) high)⟩

set_option maxHeartbeats 1600000 in
theorem scale_table : ∀ i : Slot,
    factor (word i)^27 * 3^(phase i+95) * radix^4 = radix^(index i) ∧
    19*phase i % 27 = index i := by decide +kernel

theorem scale_log (i : Slot) :
    27*Real.log (factor (word i):ℝ) + ((phase i:ℝ)+95)*Real.log 3 + 4*width =
      (index i:ℝ)*width := by
  have pos : (0:ℝ) < factor (word i) := by
    exact_mod_cast (tiles _ (List.get_mem words i)).1
  have pr : (0:ℝ) < radix := by exact_mod_cast radix_pos
  have e := congrArg (Rat.cast : ℚ → ℝ) (scale_table i).1
  push_cast at e
  have s := congrArg Real.log e
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at s
  push_cast at s
  exact s

def base := potential ref 27 (ref 0)

theorem calibrated (h : Visit x) (hi : 297 ≤ x) :
    (27*theta x + 4 - position x)*width + ((potential ref 27 x:ℝ)+94)*Real.log 3 =
      27*Real.log ((x:ℝ)+1) + (base:ℝ)*Real.log 3 := by
  obtain ⟨i,a,m⟩ := visit_mark.mp h
  have pos : (0:ℝ) < factor (word i) := by
    exact_mod_cast (tiles _ (List.get_mem words i)).1
  rw [theta,sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ width_pos.ne',
    (at_mark m).1,(at_mark m).2,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,m.value hi,base]
  push_cast
  linarith only [scale_log i]

end
end RecordWheel
end ConjectureLab.Collatz
