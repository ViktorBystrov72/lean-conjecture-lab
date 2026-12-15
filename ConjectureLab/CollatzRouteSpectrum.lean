module

public import ConjectureLab.CollatzRouteTriple
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The three components of the spectrum and the exceptional zero index
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

theorem rotated_tone (n x h s : ℕ) :
    tone ((point n x ^ (2^s))^h) = amplitude n (x*h*2^s) := by
  rw [pow_right_comm,point_mul,point_mul]
  rfl

theorem spectrum (n x : ℕ) (w : List Bool) :
    ‖transform (ensemble w) (point (n+w.length) x)‖ =
      component (n+w.length) (x*9) w * component (n+w.length) (x*(3*2^54)) w *
      component (n+w.length) (x*2^108) w := by
  induction w with
  | nil => simp [transform,ensemble,component,product]
  | cons c w ih =>
    rw [List.length_cons,← add_assoc,ensemble,join_transform,norm_mul,
      show (3:ℕ)^3 = 27 by decide,point_lower,ih,triple_norm,
      rotated_tone,rotated_tone,rotated_tone,component_step,component_step,component_step]
    ring

theorem at_dvd (l : b ≤ n) (w : List Bool) (x : ℕ) :
    27^b ∣ at_level n x w ↔ 27^b ∣ x := by
  have h := (Nat.mod_modEq (x*2^rise w) (27^n)).dvd_iff (pow_dvd_pow 27 l)
  exact h.trans (cop b (rise w)).dvd_mul_right

theorem unit_component (l : b+w.length=n) (p : x < 27^n) (q : 0 < x) (h : 27^b ∣ x) :
    component n (x*2^108) w = 0 := by
  refine vanish w l ((at_dvd (by omega : b ≤ n) w _).mpr (dvd_mul_of_dvd_left h _)) ?_
  rw [at_dvd le_rfl,(cop n 108).dvd_mul_right]
  exact Nat.not_dvd_of_pos_of_lt q p

theorem live (l : b < n) (p : ¬27^b ∣ x) (q : k ∣ 27) (j : ℕ) (w : List Bool) :
    ¬27^n ∣ at_level n (x*(k*2^j)) w := by
  rw [at_dvd le_rfl,← mul_assoc,(cop n j).dvd_mul_right]
  intro h
  apply p
  have a := (pow_dvd_pow 27 (by omega : b+1 ≤ n)).trans h
  rw [pow_succ] at a
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos q (by decide))
    ((Nat.mul_dvd_mul_left (27^b) q).trans a)

end
end ConjectureLab.Collatz.Route
