module

public import ConjectureLab.CollatzSyncRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same upper rate after prescribing arbitrary initial binary digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {D : ℕ}

def pick (b r x : ℕ) : ℝ := if x%2^b=r then 2^b else 0

theorem pick_bits (b r : ℕ) : OnBits b (pick b r) := by
  intro x y h
  rw [pick,pick,show x%2^b=y%2^b from h]

theorem pick_nonneg (b r x : ℕ) : 0 ≤ pick b r x := by unfold pick; split <;> positivity

theorem pick_le (b r x : ℕ) : pick b r x ≤ (2:ℝ)^b := by
  unfold pick
  split
  · exact le_rfl
  positivity

theorem pick_avg (l : r < 2^b) (u : b ≤ t) (f : ℕ → ℝ) :
    avg t (fun x => pick b r x*f x) = avg (t-b) (fun z => f (2^b*z+r)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [avg_split,Nat.add_sub_cancel_left]
  simp_rw [(pick_bits b r).lift,Mass.scale]
  change (∑ i ∈ range (2^b), pick b r i * avg s (fun z => f (2^b*z+i))) / 2^b = _
  rw [sum_eq_single_of_mem r (mem_range.mpr l)]
  · rw [pick,Nat.mod_eq_of_lt l,ite_eq_left rfl,mul_div_cancel_left₀ _ (by positivity)]
  intro i h g
  rw [pick,Nat.mod_eq_of_lt (mem_range.mp h),ite_eq_right g,zero_mul]

theorem pick_one (l : r < 2^b) (u : b ≤ t) : avg t (pick b r) = 1 := by
  simpa only [mul_one,avg_const] using pick_avg l u (fun _ => 1)

theorem prefix_rate (l : r < 2^b) (u : b ≤ t) (a : 0 < n)
    (w : 2*b ≤ n) (d : 2^b*(D+1) ≤ 2^n) :
    √((t:ℝ)+1)*avg (t-b) (fun z => failure t D (2^b*z+r)) ≤ 2^198*n := by
  have p := pick_nonneg b r
  rw [← pick_avg l u]
  have e := pick_one l u
  refine rate a ((remain_le p t D).trans_eq e) (fun _ g =>
    conditional g (pick_bits b r) p (pick_le b r) e a w d) ?_
  exact (avg t).nonneg fun x => mul_nonneg (p _) (mark_nonneg _)

end
end ConjectureLab.Collatz.Synchronization
