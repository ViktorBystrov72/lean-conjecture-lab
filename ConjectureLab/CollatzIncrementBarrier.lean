module

public import ConjectureLab.CollatzIncrementBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing one sublinear depth on a window and short returns at potential maxima
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem barrier_hit (a : Budget B D) (b : x ≤ B) (h : Flux.Crossing B x t) :
    let z := orbit shortcut t x
    B < z ∧ 2*z ≤ 3*B+1 ∧ z%3=2 ∧ 1/(32*x) ≤ portion (D+1) z := by
  obtain ⟨g,e,r,_⟩ := crossing b h
  let z := orbit shortcut t x
  have u : ¬3 ∣ z := by unfold z; omega
  obtain ⟨y,m,v,i,l,q⟩ := short_unit u (show orbit shortcut t x = z by rfl)
  have j : oddSteps i y < D+1 :=
    Nat.lt_succ_of_le ((oddSteps_le i y).trans (l.trans (a.exit h)))
  have w : (16:ℝ)*y ≤ 32*x := by exact_mod_cast (by omega : 16*y ≤ 32*x)
  have f := early_path v (show Path i (oddSteps i y) y z from ⟨q,rfl⟩) j
  refine ⟨g,e,r,le_trans (one_div_le_one_div_of_le (by have := unit_pos v; positivity) w) ?_⟩
  rw [portion_eq _ u,div_le_div_iff₀ (by have := unit_pos v; positivity)
    (unit_pos u),one_mul,mul_comm]
  exact f

structure Barrier (m B D : ℕ) : Prop where
  wide : m ≤ B
  room : Budget B D
  loops : ∀ z ≤ B, 2 < z → crest z → ∀ p ≤ D, 0 < p → orbit shortcut p z ≠ z
  edge : ∀ z, B < z → 2*z ≤ 3*B+1 → z%3=2 → portion (D+1) z ≤ 1/(32*m+1)

theorem Barrier.bounded (h : Barrier m B D) (q : 0 < x) (l : x ≤ m) (t : ℕ) :
    orbit shortcut t x ≤ B := by
  by_contra! e
  obtain ⟨i,_,a⟩ := Flux.cross_by q e
  obtain ⟨b,c,u,f⟩ := barrier_hit h.room (l.trans h.wide) a
  have g : (32:ℝ)*x < 32*m+1 := by exact_mod_cast (by omega : 32*x < 32*m+1)
  exact (one_div_lt_one_div_of_lt (by positivity) g).not_ge (f.trans (h.edge _ b c u))

end
end ConjectureLab.Collatz.Increments
