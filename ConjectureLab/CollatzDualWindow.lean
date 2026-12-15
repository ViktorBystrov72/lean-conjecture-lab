module

public import ConjectureLab.CollatzDualTriple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly three ones in six readings beginning with a one
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem ending (e : orbit shortcut 4 x = 1) :
    x=1 ∨ x=4 ∨ x=5 ∨ x=16 := by
  change shortcut (shortcut (shortcut (shortcut x))) = 1 at e
  have c := Delays.ends_even e
  simp only [shortcut] at c
  split_ifs at c <;> omega

theorem last_window (e : orbit shortcut 4 x = 1) :
    bit x = 0 ∧ ones 4 x = 2 ∧ ones 6 x = 3 ∧ bit (orbit shortcut 6 x) = 0 := by
  rcases ending e with rfl|rfl|rfl|rfl <;> decide +kernel

theorem two_bits (p : 0 < x) (s : ℕ) :
    bit (orbit shortcut s x) + bit (orbit shortcut (s+1) x) ≤ 1 := by
  rcases bit_cases (orbit shortcut s x) with a|a
  · have := bit_cases (orbit shortcut (s+1) x)
    omega
  rw [a,shortcut_orbit_add]
  change 1 + bit (shortcut (orbit shortcut s x)) ≤ 1
  rw [no_adjacent (shortcut_positive p s) a]

theorem six (p : 0 < x) (a : bit x = 0) (l : ones 6 x = 3) :
    orbit shortcut 4 x = 1 := by
  have c := ones_sum 6 x
  rw [l,count] at c
  simp only [sum_range_succ,sum_range_zero,show orbit shortcut 0 x = x by rfl,a] at c
  have h : test (orbit shortcut 1 x) := by
    have v := two_bits p 1
    have w := two_bits p 2
    have r := two_bits p 3
    have u := two_bits p 4
    have t := bit_cases (orbit shortcut 1 x)
    have s := bit_cases (orbit shortcut 5 x)
    norm_num only at c v w r u
    unfold test
    rw [← shortcut_orbit_add]
    norm_num only
    constructor <;> omega
  rw [show 4=1+3 by decide,shortcut_orbit_add]
  rcases (test_iff (shortcut_positive p 1)).mp h with m|m <;> rw [m] <;> rfl

end
end ConjectureLab.Collatz.BinaryReadings
