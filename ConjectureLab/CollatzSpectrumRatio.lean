module

public import ConjectureLab.CollatzSpectrumFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A universal ratio bound for partners of a dilated periodic point
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Periods

theorem early (e : Meet t (2^k*v) w) (a : t ≤ k) : 2^k*v = w := by
  have g := (halves k v).2
  rw [← Nat.add_sub_of_le a,oddSteps_add,Nat.add_sub_of_le a] at g
  have h : oddSteps t (2^k*v) = 0 := by omega
  have f := restore t w
  rw [← e.1,← e.2,← restore,h] at f
  exact f.symm

theorem first_square (pw : 0 < w) (e : Meet t x w)
    (f : ∀ i < t, orbit shortcut i w ∉ periodicPoints) :
    x^2 < 3*w^2 := by
  have hi := transient_square pw f
  rw [← e.1,← e.2] at hi
  have lo := Nat.pow_le_pow_left (shortcut_envelope t x).1 2
  have a := lo.trans_lt hi
  rw [mul_comm _ x,mul_pow,mul_pow,← mul_assoc] at a
  exact Nat.lt_of_mul_lt_mul_right a

/-- The constant does not depend on the cycle, the number of
initial halvings, or the depth of synchronization. -/
theorem ratio (pv : 0 < v) (c : v ∈ periodicPoints) (s : Same (2^k*v) w) :
    (2^k*v)^2 < 3*w^2 := by
  have p : 0 < 2^k*v := by positivity
  have h : ∃ t, Meet t (2^k*v) w := s.together p
  have e := Nat.find_spec h
  rcases le_or_gt (Nat.find h) k with a|a
  · rw [← early e a]
    have : 0 < (2^k*v)^2 := by positivity
    omega
  have b : orbit shortcut k (2^k*v) ∈ periodicPoints := (halves k v).1.symm ▸ c
  exact first_square (s.pos p) e (before_meeting b a e fun _ => Nat.find_min h)

theorem ratio_lt (pv : 0 < v) (c : v ∈ periodicPoints) (s : Same (2^k*v) w) :
    2^k*v < 2*w := by
  have a := ratio pv c s
  by_contra! b
  nlinarith only [a,Nat.pow_le_pow_left b 2]

end
end ConjectureLab.Collatz.Spectrum
