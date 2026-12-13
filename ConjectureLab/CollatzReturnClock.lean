module

public import ConjectureLab.CollatzReturnLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The elapsed time and the number of wraps

A wrap changes the elapsed time by one reference period. The
multiplicative height correction over the returns collapses to the
single correction over the entire shortcut segment.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def ticks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => jumpTime x + ticks n (nextVisit x)

def wraps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => bitAt x + wraps n (nextVisit x)

def state (n x : ℕ) := orbit nextVisit n x

variable {x : ℕ}

theorem state_succ (n x : ℕ) : state (n+1) x = state n (nextVisit x) := rfl

theorem state_add (i j x : ℕ) : state (i+j) x = state j (state i x) := by
  induction i generalizing x with
  | zero => rw [zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,state_succ,ih,state_succ]

theorem wraps_add (i j x : ℕ) : wraps (i+j) x = wraps i x + wraps j (state i x) := by
  induction i generalizing x with
  | zero => rw [zero_add,wraps,zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,wraps,ih,wraps,add_assoc,state_succ]

theorem ticks_spec (n x : ℕ) :
    n ≤ ticks n x ∧ ticks n x ≤ 38*n ∧ state n x=orbit shortcut (ticks n x) x := by
  induction n generalizing x with
  | zero => exact ⟨le_rfl,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨l,r,e⟩ := ih (nextVisit x)
    obtain ⟨p,q,_⟩ := jump_spec x
    rw [ticks,state_succ,e,shortcut_orbit_add]
    exact ⟨by omega,by omega,rfl⟩

theorem Marked.iterate (m : Marked x) (n : ℕ) : Marked (state n x) := by
  induction n generalizing x with
  | zero => exact m
  | succ n ih => exact ih m.next

theorem Marked.elapsed (m : Marked x) (n : ℕ) :
    position x+ticks n x = 19*n+27*wraps n x+position (state n x) := by
  induction n generalizing x with
  | zero => simp [ticks,wraps,state,orbit]
  | succ n ih =>
    have := ih m.next
    have := m.time
    rw [ticks,wraps,state_succ]
    omega

theorem Marked.cumulative (m : Marked x) (n : ℕ) :
    (radix:ℝ)^wraps n x*(location (state n x):ℝ) =
      (stride:ℝ)^n*(location x:ℝ)*gain (ticks n x) x := by
  induction n generalizing x with
  | zero =>
    have p : (x:ℝ) ≠ 0 := by exact_mod_cast m.pos.ne'
    simp [wraps,state,ticks,gain,height,orbit,oddSteps,p]
  | succ n ih =>
    rw [wraps,pow_add,mul_assoc,state_succ,ih m.next,ticks,gain_add m.pos,pow_succ]
    change _ = _ * (_ * gain _ (nextVisit x))
    linear_combination (stride:ℝ)^n * gain (ticks n (nextVisit x)) (nextVisit x) * m.lift


end
end ReturnRotation
end ConjectureLab.Collatz
