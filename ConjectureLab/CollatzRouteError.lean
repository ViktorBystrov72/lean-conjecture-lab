module

public import ConjectureLab.CollatzRouteIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An additive bound independent of the height of the target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

/-- Charge one third per odd input. The suffix starts at least as
high as the target, so its linear multiplier is at most one. -/
theorem Higher.error (p : Higher t d x z) (a : 0 < z) :
    3*(2^t*z) ≤ 3*(3^d*x) + d*2^t := by
  induction t generalizing x d with
  | zero =>
    have e : x = z := p.1.1
    have g : 0 = d := p.1.2
    simp [← g,e]
  | succ t ih =>
    let k := oddSteps t (shortcut x)
    have q : Higher t k (shortcut x) z :=
      ⟨⟨p.1.1,rfl⟩,fun i l => p.2 (i+1) (by omega)⟩
    have b := ih q
    have h := p.1.2
    change k + (if x%2=0 then 0 else 1) = d at h
    by_cases l : x%2=0
    · rw [ite_eq_left l,add_zero] at h
      have g : 2*shortcut x = x := by rw [shortcut,ite_eq_left l]; omega
      rw [← h,pow_succ]
      linarith only [b,congrArg (fun u => 3^k*u) g]
    rw [ite_eq_right l] at h
    have g : 2*shortcut x = 3*x+1 := by rw [shortcut,ite_eq_right l]; omega
    have r := (shortcut_envelope (t+1) x).1
    rw [p.1.1,p.1.2,← h] at r
    have v : z < x := p.2 0 (by omega)
    have u : 3^(k+1) ≤ 2^(t+1) :=
      Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ v.le).trans r) a
    rw [← h,pow_succ,pow_succ]
    rw [pow_succ,pow_succ] at u
    linarith only [b,congrArg (fun y => 3^k*y) g,u]

theorem Higher.halve (a : 0 < z) (p : Higher t d x (2^k*z)) :
    Higher (t+k) d x z :=
  p.join (show Higher k 0 (2^k*z) z from
    ⟨halves k z,fun _ l => down_to a l⟩)

theorem Higher.localize (a : 0 < z) (p : Higher t d x (2^k*z)) (l : d ≤ 2^j) :
    3^d*x ≤ 2^(t+k)*z ∧ 2^(t+k)*z < 3^d*x+2^(t+j) := by
  have b := (shortcut_envelope t x).1
  rw [p.1.1,p.1.2] at b
  rw [pow_add,mul_assoc,pow_add]
  have g := p.error (by positivity)
  have q := Nat.mul_le_mul_left (2^t) l
  rw [mul_comm (2^t) d] at q
  have := Nat.two_pow_pos (t+j)
  rw [pow_add] at this
  omega

end
end ConjectureLab.Collatz.Route
