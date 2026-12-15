module

public import ConjectureLab.CollatzIncrementRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Each individual contribution becomes constant
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def lasting (x : ℕ) : ℝ :=
  if 1 < x ∧ ¬2 ∣ x ∧ Bottom x then max 0 ((least (grow x) - 3*x) / x) else 0

theorem forever : (∀ d, Live d x) ↔ 1 < x ∧ ¬2 ∣ x ∧ Bottom x := by
  refine ⟨fun h => ⟨(h 0).1,(h 0).2.1,bottom_no_drop.mpr fun d a =>
    (h d).2.2 (a.later (h 0).pos (Nat.le_succ d))⟩,?_⟩
  exact fun ⟨l,o,b⟩ _ => ⟨l,o,bottom_no_drop.mp b _⟩

theorem rate_stable (x : ℕ) : ∀ᶠ d in atTop, rate d x = lasting x := by
  by_cases h : ∀ d, Live d x
  · filter_upwards [settled (show 0 < grow x from positive (h 0).pos 1)] with d v
    rw [rate,lasting,ite_eq_left (h d),ite_eq_left (forever.mp h),increment,v]
  rw [forever] at h
  have a := mt forever.mp h
  push Not at a
  obtain ⟨i,f⟩ := a
  filter_upwards [eventually_ge_atTop i] with d l
  rw [rate,lasting,ite_eq_right h,ite_eq_right (fun p : Live d x => f (p.down l))]

theorem lasting_le (d x : ℕ) : lasting x ≤ rate d x := by
  obtain ⟨i,h,l⟩ := ((rate_stable x).and (eventually_ge_atTop d)).exists
  rw [← h]
  exact rate_steps x l

theorem lasting_pos :
    0 < lasting x ↔ 1 < x ∧ ¬2 ∣ x ∧ Bottom x ∧ Rising x := by
  rw [lasting]
  split
  next h =>
    obtain ⟨l,o,b⟩ := h
    have p : 0 < x := by omega
    rw [lt_max_iff,lt_self_iff_false,false_or,div_pos_iff_of_pos_right (by positivity),
      sub_pos,Rising,least_bottom p b]
    simp only [l,o,b,not_false_eq_true,true_and]
  next h =>
    simp only [lt_self_iff_false,false_iff]
    exact fun a => h ⟨a.1,a.2.1,a.2.2.1⟩

theorem positive_iff : (∃ x, 0 < lasting x) ↔ ¬CollatzConjecture := by
  constructor
  · rintro ⟨x,g⟩ c
    obtain ⟨l,o,b,_⟩ := lasting_pos.mp g
    exact l.ne' (odd_bottom o b (c _ (by omega)))
  intro h
  unfold CollatzConjecture at h
  push Not at h
  obtain ⟨n,p,m⟩ := h
  obtain ⟨x,l,o,b,r,_⟩ := witness p m
  exact ⟨_,lasting_pos.mpr ⟨l,o,b,r⟩⟩

end
end ConjectureLab.Collatz.Increments
