module

public import ConjectureLab.CollatzMismatchLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same finite budget works for every positive integer through n
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- The first mismatch is at input j on the unmodified orbit.
The auxiliary prefix is made of w exact halvings. -/
structure Frame (n p x w j k : ℕ) : Prop where
  positive : 0 < x
  shift : 3 ≤ w
  large : 3*(2*n+1) ≤ 2^w*x
  time : w+j+1 ≤ p
  stop : Break (w+j+1) (2^w*x)
  suffix : Pick (w+j+1) k

theorem Frame.lower (f : Frame n p x w j k) : Nat.log 2 x < j := by
  have a := f.positive
  have h := small_source (f.stop.first_narrow (by positivity)).1
  rw [Nat.add_sub_cancel,pow_add] at h
  exact Nat.log_lt_of_lt_pow a.ne' (lt_of_mul_lt_mul_left' h)

theorem Frame.matching (f : Frame n p x w j k) (a : i < j) :
    bit (orbit shortcut i x)=reference (w+i) := by
  have z := f.stop.matching (by omega : w+i+1 < w+j+1)
  rwa [shortcut_orbit_add,(Partners.halves _ _).1] at z

theorem Frame.change (f : Frame n p x w j k) :
    reference (w+j)=0 ∧ bit (orbit shortcut j x)=1 := by
  have z := f.stop.change
  rwa [shortcut_orbit_add,(Partners.halves _ _).1] at z

theorem Frame.exit_mem (f : Frame n p x w j k) :
    orbit shortcut (j+1) x ∈ Palindrome.exits k := by
  have a := f.positive
  have v := (f.stop.picked f.suffix).exit_mem (shortcut_positive (by positivity) _)
  rw [← shortcut_orbit_add,Nat.sub_add_cancel f.suffix.length,Nat.add_assoc,
    shortcut_orbit_add,(Partners.halves _ _).1] at v
  exact v

end
end ConjectureLab.Collatz.Mismatch
