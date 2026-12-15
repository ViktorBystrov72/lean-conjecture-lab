module

public import ConjectureLab.CollatzTiltPrescribed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A necessary inequality at every intermediate state of a synchronized block
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

variable {D : ℕ}

theorem even_length (g : Run t x D) :
    D+1 ≤ 2^(t-oddSteps t x) := by
  have e := shortcut_count_lower t (x+D)
  rw [← (g D le_rfl).1,← (g D le_rfl).2] at e
  have d := Nat.le_of_mul_le_mul_left (e.trans (shortcut_even_envelope t x)) (by positivity)
  omega

theorem remaining (g : Run (s+t) x D) (b : i ≤ D) :
    3^oddSteps s (x+i) * (x+D+1) ≤
      2^s * (orbit shortcut s (x+i)+2^(t-oddSteps t (orbit shortcut s (x+i)))) := by
  have e := shortcut_count_lower (s+t) (x+D)
  rw [← (g D le_rfl).1,← (g D le_rfl).2,(g i b).1,(g i b).2,
    oddSteps_add,shortcut_orbit_add,pow_add,mul_comm (3^oddSteps s (x+i)),pow_add 2,
    mul_assoc (2^s)] at e
  have h := e.trans (Nat.mul_le_mul_left _ (shortcut_even_envelope _ _))
  rw [mul_assoc,mul_left_comm (2^s)] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem odd_restriction (g : Run (s+t) x D) (b : i ≤ D) (a : 2^s ∣ x+i+1) :
    3^s*(D-i)+2^s ≤ 2^s * 2^(s+t-oddSteps (s+t) x) := by
  have e := remaining g b
  rw [oddSteps_run a] at e
  have v := shortcut_odd_run a
  rw [(g i b).2,oddSteps_add,oddSteps_run a,Nat.add_sub_add_left]
  have f : x+D+1 = x+i+1+(D-i) := by omega
  rw [f,mul_add,← v,mul_add,mul_one,mul_add] at e
  omega

end
end ConjectureLab.Collatz.Tilt
