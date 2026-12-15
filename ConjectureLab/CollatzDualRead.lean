module

public import ConjectureLab.CollatzDualPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The restored image at any selected one and its binary remainder
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

theorem enough (p : 0 < x) (a : ℕ) :
    oddSteps (position x a) x = a+Nat.log 3 (orbit shortcut (position x a) x) := by
  have c := ((restored p a _).mpr rfl).1
  have l := raw p (position x a)
  omega

theorem restart (p : 0 < x) (l : a ≤ oddSteps t x) :
    orbit shortcut t (orbit grow a x) = orbit shortcut t x ∧
      oddSteps t (orbit grow a x)+a = oddSteps t x := by
  obtain ⟨s,c,h⟩ := cut p l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [← h,restore,shortcut_orbit_add,oddSteps_add,(halves _ _).1,(halves _ _).2,
    shortcut_orbit_add s r x,oddSteps_add s r x]
  exact ⟨rfl,by omega⟩

theorem at_position (p : 0 < x) (e : position x a = t) :
    orbit shortcut t (orbit grow a x) = orbit shortcut t x ∧
      oddSteps t (orbit grow a x) = Nat.log 3 (orbit shortcut t x) := by
  have h := enough p a
  rw [e] at h
  obtain ⟨b,c⟩ := restart p (show a ≤ oddSteps t x by omega)
  exact ⟨b,by omega⟩

theorem binary (p : 0 < x) (e : position x a = t) :
    2^t ≤ orbit grow a x ∧ orbit grow a x < 2^(t+1) := by
  rw [← e,position]
  exact ⟨Nat.pow_log_le_self 2 (grows p _).ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem remainder (p : 0 < x) (e : position x a = t) (g : orbit grow a x = 2^t+z) :
    z < 2^t ∧ orbit shortcut t x = 3^oddSteps t z + orbit shortcut t z ∧
      Nat.log 3 (orbit shortcut t x) = oddSteps t z := by
  have b := (binary p e).2
  rw [g,pow_succ] at b
  obtain ⟨l,r⟩ := at_position p e
  rw [g,← mul_one (2^t),orbit_shortcut_affine,mul_one] at l
  rw [g,← mul_one (2^t),oddSteps_affine] at r
  exact ⟨by omega,l.symm,r.symm⟩

end
end ConjectureLab.Collatz.BinaryReadings
