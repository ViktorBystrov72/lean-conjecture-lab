module

public import ConjectureLab.CollatzTransitionBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reducing a possible extra edge to its minimum

Split a true path at any point of minimum height, including
either endpoint. The two tests keep only an upper constraint on
the initial value and a lower constraint on the final value.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {i j : Slot} {z c r x m t a b e k h : ℕ}

def band (c k e : ℕ) := 3^e*(c+1)/2^k

def Forward (m k A B : ℕ) : Prop :=
  (∀ l ≤ k, m ≤ orbit shortcut l m) ∧
    3^oddSteps k m*A ≤ B*orbit shortcut k m

def Back (m c k e : ℕ) : Prop :=
  ∃ x a, (∀ l ≤ k, m ≤ orbit shortcut l x) ∧
    orbit shortcut k x=m ∧ oddSteps k x+a=e ∧ x<3^a*(c+1)

structure Test (f : Entry) (k e m : ℕ) : Prop where
  short : k ≤ f.2.2.1
  stop : e < 35
  low : 8192 ≤ m
  high : m < 72000
  left : band f.1 k e ≤ m+13
  right : m ≤ band f.1 k e+13
  tail : Forward m (f.2.2.1-k) (3^e*f.2.1) (3^f.2.2.2)
  head : Back m f.1 k e

theorem extra_bad : ∀ f ∈ extra, 3^f.2.2.2*(f.1+1) ≤ 2^f.2.2.1*f.2.1 := by
  decide +kernel

theorem lower_end (eq : e+oddSteps (t-k) m=b+h)
    (finish : 3^b*r ≤ orbit shortcut (t-k) m) :
    3^oddSteps (t-k) m*(3^e*r) ≤ 3^h*orbit shortcut (t-k) m := by
  rw [← mul_assoc,mul_comm _ (3^e),← pow_add,eq,pow_add,mul_comm (3^b),mul_assoc]
  exact Nat.mul_le_mul_left _ finish

theorem end_comparison (le : k ≤ t) (eq : e+oddSteps (t-k) m=b+h)
    (finish : 3^b*r ≤ orbit shortcut (t-k) m)
    (bad : 3^h*(c+1) ≤ 2^t*r) :
    3^(e+oddSteps (t-k) m)*(c+1) ≤ 2^(k+(t-k))*orbit shortcut (t-k) m := by
  rw [eq,Nat.add_sub_of_le le,pow_add,mul_assoc]
  apply (Nat.mul_le_mul_left _ bad).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ finish

theorem Hop.minimum (f : Hop 8192 (path x) t i j a b)
    (miss : entry i j t ∉ entries) :
    ∃ k e m, Test (entry i j t) k e m := by
  have more := (f.cases le_rfl).resolve_left miss
  have bad : 3^shift i j t*(word i+1) ≤ 2^t*word j := extra_bad _ more
  obtain ⟨k,mem,least⟩ := (range (t+1)).exists_min_image (path x)
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  have le : k ≤ t := Nat.le_of_lt_succ (mem_range.mp mem)
  let m := orbit shortcut k x
  let e := oddSteps k x+a
  have minAll (l : ℕ) (hl : l ≤ t) : m ≤ orbit shortcut l x :=
    least l (mem_range.mpr (Nat.lt_succ_of_le hl))
  have low : 8192 ≤ m := f.high k le
  have high : m < 72000 := by
    by_contra! large
    have big : Hop 72000 (path x) t i j a b :=
      {f with high := fun l hl => large.trans (minAll l hl)}
    exact miss (big.graph le_rfl)
  have tail (l : ℕ) (hl : l ≤ t-k) : m ≤ orbit shortcut l m := by
    change m ≤ orbit shortcut l (orbit shortcut k x)
    rw [← shortcut_orbit_add]
    exact minAll _ (by omega)
  have depth : e+oddSteps (t-k) m=b+shift i j t := by
    have h := (f.difference (by decide)).1
    rw [path_weight,← Nat.add_sub_of_le le] at h
    rw [oddSteps_add,Nat.add_sub_of_le le] at h
    unfold m e
    omega
  have finish : 3^b*word j ≤ orbit shortcut (t-k) m := by
    unfold m
    rw [← shortcut_orbit_add,Nat.add_sub_of_le le]
    exact f.last.range.1
  have short := f.short le_rfl
  have left := end_near (fun l hl => tail l hl.le) (end_comparison le depth finish bad)
    low (by omega)
  have start : x < 3^a*(word i+1) := f.first.range.2
  refine ⟨k,e,m,le,band_index left (by omega) high,low,high,?_,?_,
    ⟨tail,lower_end depth finish⟩,x,a,fun l hl => minAll l (hl.trans le),rfl,rfl,start⟩
  · change 3^e*(word i+1)/2^k ≤ m+13
    exact Nat.div_le_of_le_mul left
  · exact start_near (fun l hl => minAll l (hl.le.trans le)) start rfl rfl (by omega)

end
end Transitions
end ConjectureLab.Collatz
