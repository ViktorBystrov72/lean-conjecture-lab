module

public import ConjectureLab.CollatzMismatchBreak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fixed reference word and the sign of its first disagreement
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

def reference (j : ℕ) := rank j+1-rank (j+1)

theorem rank_step (j : ℕ) : rank (j+1) ≤ rank j+1 := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by positivity)
  rw [pow_succ 2,Nat.succ_eq_add_one,pow_succ 3]
  have e : 2^j < 3^(rank j+1) := Nat.lt_pow_succ_log_self (by decide) _
  omega

theorem Break.matching (h : Break t x) (a : j+1 < t) :
    bit (orbit shortcut j x) = reference j := by
  rw [reference,h.prefix a,h.prefix (by omega : j < t)]
  have := Palindrome.ones_step j x
  omega

theorem Break.change (h : Break (j+1) x) :
    reference j=0 ∧ bit (orbit shortcut j x)=1 := by
  have a := h.prefix (by omega : j < j+1)
  have l := h.last
  have b := Palindrome.ones_step j x
  have c := bit_cases (orbit shortcut j x)
  have v := rank_step j
  unfold reference
  omega

/-- The shift is chosen using x alone, independently of all observed digits. -/
theorem reading (h : Schedule n p u q v) (o : x%2=1) (a : x ≤ n)
    (f : Peak x p r) :
    ∃ j, r+j < p ∧ Break (r+j+1) (2^r*x) ∧
      (∀ i < j, bit (orbit shortcut i x)=reference (r+i)) ∧
      reference (r+j)=0 ∧ bit (orbit shortcut j x)=1 := by
  obtain ⟨t,l,c,e⟩ := h.stop o a f
  obtain ⟨j,b⟩ := Nat.exists_eq_add_of_le (show r+1 ≤ t from l)
  rw [show t=r+j+1 by omega] at e
  refine ⟨j,by omega,e,fun i w => ?_,e.change.1,?_⟩
  · have z := e.matching (by omega : r+i+1 < r+j+1)
    rwa [shortcut_orbit_add,(Partners.halves _ _).1] at z
  have z := e.change.2
  rwa [shortcut_orbit_add,(Partners.halves _ _).1] at z

end
end ConjectureLab.Collatz.Mismatch
