module

public import ConjectureLab.CollatzPalindromeSharp
public import ConjectureLab.CollatzRecordStepSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The record immediately after the first one in a given tolerance
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem record_rank (a : Markers.Record p u) : rank p = u := by
  have l := Markers.binary_longer a.gap
  apply Nat.log_eq_of_pow_le_of_lt_pow a.gap.le
  rw [pow_succ]
  by_cases g : 1 < p
  · have h := a.best 1 g 0 (by decide)
    simp only [pow_zero,mul_one,pow_one] at h
    have : 0 < 3^u := by positivity
    omega
  obtain ⟨rfl,rfl⟩ : p=1 ∧ u=0 := by omega
  decide

theorem after_record (a : Markers.Record q v) :
    ∃ p u, Neighbor p u q v := by
  classical
  have h : ∃ p, q < p ∧ ∃ u, Markers.Record p u := by
    obtain ⟨p,u,g,f⟩ := Markers.record_near (3^q)
    exact ⟨p,(f.deep le_rfl).trans (Markers.binary_longer g.gap),u,g⟩
  obtain ⟨b,u,f⟩ := Nat.find_spec h
  obtain ⟨j,w,g⟩ := neighbor f (by have := Markers.binary_longer a.gap; omega)
  have e : q=j := (g.no_middle b a).antisymm (le_of_not_gt fun z =>
    Nat.find_min h g.short ⟨z,w,g.previous⟩)
  subst j
  have l := (record_rank g.previous).symm.trans (record_rank a)
  subst w
  exact ⟨_,_,g⟩

/-- q is the first positive record close enough for 2n+1, and p is its successor. -/
structure Schedule (n p u q v : ℕ) : Prop where
  first : RecordSteps.First (2*n+1) q v
  pair : Neighbor p u q v

theorem schedule (n : ℕ) : ∃ p u q v, Schedule n p u q v := by
  obtain ⟨q,v,f⟩ := first_exists (show 0 < 2*n+1 by omega)
  obtain ⟨p,u,g⟩ := after_record f.recd
  exact ⟨p,u,q,v,f,g⟩

end
end ConjectureLab.Collatz.Mismatch
