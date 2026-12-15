module

public import ConjectureLab.CollatzDualInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaps of one or two in the binary positions and their ternary readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem next_one (p : 0 < x) (e : position x a = t) :
    position x (a+1) = t+1+bit (orbit shortcut (t+1) x) := by
  obtain ⟨l,c⟩ := (restored p a t).mpr e
  have h := ones_step t x
  rw [c,l] at h
  by_cases g : bit (orbit shortcut (t+1) x) = 1
  · rw [g,← restored p]
    have j := ones_step (t+1) x
    rw [g] at j
    refine ⟨by omega,?_⟩
    rw [shortcut_orbit_add (t+1) 1]
    exact no_adjacent (shortcut_positive p _) g
  have b := (bit_cases (orbit shortcut (t+1) x)).resolve_right g
  rw [b,add_zero,← restored p]
  exact ⟨by omega,b⟩

theorem stride (p : 0 < x) (a : ℕ) :
    position x (a+1) = position x a+1 ∨ position x (a+1) = position x a+2 := by
  rw [next_one p (show position x a = position x a from rfl)]
  have := bit_cases (orbit shortcut (position x a+1) x)
  omega

theorem ordered (p : 0 < x) : StrictMono (position x) :=
  strictMono_nat_of_lt_succ fun a => by have := stride p a; omega

theorem spread (p : 0 < x) (a b : ℕ) :
    position x a+b ≤ position x (a+b) ∧ position x (a+b) ≤ position x a+2*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have := stride p (a+b)
    rw [← Nat.add_assoc a]
    omega

end
end ConjectureLab.Collatz.BinaryReadings
