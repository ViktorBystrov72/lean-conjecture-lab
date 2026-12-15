module

public import ConjectureLab.CollatzIncrementDiagonal
public import ConjectureLab.CollatzFluxFirstExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short inverse path at every first crossing
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem short_unit (u : ¬3 ∣ z) (p : orbit shortcut t x = z) :
    ∃ y ≤ 2*x, ¬3 ∣ y ∧ ∃ i ≤ t, orbit shortcut i y = z := by
  induction t generalizing x with
  | zero =>
    have e : x = z := p
    exact ⟨x,by omega,by rwa [e],0,le_rfl,p⟩
  | succ t ih =>
    have q : orbit shortcut t (shortcut x) = z := p
    by_cases e : x%2 = 0
    · obtain ⟨y,h,v,i,l,r⟩ := ih q
      rw [shortcut,ite_eq_left e] at h
      exact ⟨y,by omega,v,i,by omega,r⟩
    exact ⟨shortcut x,by rw [shortcut,ite_eq_right e]; omega,
      by rw [shortcut,ite_eq_right e]; omega,t,by omega,q⟩

theorem diag_early (p : orbit shortcut t x = z) (e : t < z) (u : ¬3 ∣ z) :
    1/(32*x) ≤ diagonal z := by
  obtain ⟨y,h,v,i,l,q⟩ := short_unit u p
  have a : (16:ℝ)*y ≤ 32*x := by exact_mod_cast (by omega : 16*y ≤ 32*x)
  exact (one_div_le_one_div_of_le (by have := unit_pos v; positivity) a).trans
    (diag_path v (show Path i (oddSteps i y) y z from ⟨q,rfl⟩)
      ((oddSteps_le i y).trans_lt (l.trans_lt e)))

theorem crossing (h : x ≤ B) (e : Flux.Crossing B x t) :
    let z := orbit shortcut t x
    B < z ∧ 2*z ≤ 3*B+1 ∧ z%3 = 2 ∧ 1/(32*x) ≤ diagonal z := by
  have a := e.high
  cases t with
  | zero => exact (a.not_ge h).elim
  | succ t =>
    have b := e.last.short
    obtain ⟨c,o,_⟩ := Flux.mem_outward.mp e.last.last
    have f : 2*orbit shortcut (t+1) x = 3*orbit shortcut t x+1 := by
      rw [shortcut_orbit_add t 1]
      change 2*shortcut (orbit shortcut t x) = _
      rw [shortcut,ite_eq_right (by omega)]
      omega
    exact ⟨a,by omega,by omega,
      diag_early (t:=t+1) (x:=x) rfl (by omega) (by omega)⟩

theorem cross_high (p : 0 < x) (h : x ≤ B) (e : B < orbit shortcut t x) :
    ∃ z, B < z ∧ 2*z ≤ 3*B+1 ∧ z%3=2 ∧ 1/(32*x) ≤ diagonal z := by
  obtain ⟨i,_,c⟩ := Flux.cross_by p e
  exact ⟨_,crossing h c⟩

end
end ConjectureLab.Collatz.Increments
