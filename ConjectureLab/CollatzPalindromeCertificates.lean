module

public import ConjectureLab.CollatzPalindromeRecognize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificates for all minimum positions and exits at lengths 8, 27 and 46
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

def eight : Claim := fun i m y => decide (i=7 ∧ m=2 ∧ y=1)

def twentySeven : Claim := fun i m y => decide (i=21 ∧ m=7 ∧ y=10)

def fortySix : Claim := fun i m y => decide (
  (i=3 ∧ m=91 ∧ y=244) ∨
  ((i=19 ∧ m=27 ∨ i=22 ∧ m=31 ∨ i=23 ∧ m=47) ∧ y=251) ∨
  ((i=40 ∧ m=7 ∨ i=41 ∧ m=11) ∧ y=10))

set_option maxRecDepth 8192 in
theorem check8 : check 8 eight 52 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem check27 : check 27 twentySeven 237 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem check46 : check 46 fortySix 620 = true := by decide +kernel

theorem at8 (p : 0 < x) (h : Minimal 8 x) (b : Bottom 8 x i m) :
    i=7 ∧ m=2 ∧ orbit shortcut 8 x=1 :=
  of_decide_eq_true (sound check8 (by decide +kernel) p h b)

theorem at27 (p : 0 < x) (h : Minimal 27 x) (b : Bottom 27 x i m) :
    i=21 ∧ m=7 ∧ orbit shortcut 27 x=10 :=
  of_decide_eq_true (sound check27 (by decide +kernel) p h b)

theorem at46 (p : 0 < x) (h : Minimal 46 x) (b : Bottom 46 x i m) :
    (i=3 ∧ m=91 ∧ orbit shortcut 46 x=244) ∨
    ((i=19 ∧ m=27 ∨ i=22 ∧ m=31 ∨ i=23 ∧ m=47) ∧ orbit shortcut 46 x=251) ∨
    ((i=40 ∧ m=7 ∨ i=41 ∧ m=11) ∧ orbit shortcut 46 x=10) :=
  of_decide_eq_true (sound check46 (by decide +kernel) p h b)

end
end ConjectureLab.Collatz.Palindrome
