module

public import ConjectureLab.CollatzIncrementShare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairs of odd inputs on a bounded cycle
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

structure Top (n p N : ℕ) : Prop where
  lap : Periods.Lap n p
  at_top : N ∈ vertices n p
  bound : ∀ y ∈ vertices n p, y ≤ N

theorem Top.positive (c : Top n p N) : 0 < N := c.lap.vertex_pos c.at_top

theorem Top.previous (c : Top n p N) {z : ℕ} (b : z ∈ vertices n p) :
    ∃ y ∈ vertices n p, ∃ k > 0, 3*y+1 = 2^k*z ∧ 3*y+1 ≤ 2*N := by
  obtain ⟨w,a,e⟩ := c.lap.parent b
  have u := c.bound _ b
  have l := c.lap.vertex_pos b
  by_cases h : w%2=0
  · have r : w = 2*z := by rw [shortcut,ite_eq_left h] at e; omega
    obtain ⟨y,f,k,m,q,g⟩ := c.previous a
    exact ⟨y,f,k+1,by omega,by rw [q,r,pow_succ,mul_assoc],g⟩
  rw [shortcut,ite_eq_right h] at e
  exact ⟨w,a,1,by decide,by rw [pow_one]; omega,by omega⟩
termination_by N-z
decreasing_by have := c.bound _ a; omega

theorem consecutive_size (m : 0 < k) (a : 3*x+1 = 2^k*y) (b : 3*x+1 ≤ 2*N)
    (e : 3*y+1 ≤ 2*N) : 2*x ≤ N ∨ 2*y ≤ N := by
  rcases eq_or_lt_of_le (show 1 ≤ k from m) with rfl|l
  · rw [pow_one] at a
    omega
  have f : 4*y ≤ 2^k*y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k from l))
  omega

theorem pair_cost (m : 0 < k) (a : 3*x+1 = 2^k*y) (b : 3*x+1 ≤ 2*N)
    (e : 3*y+1 ≤ 2*N) (u : 0 < x) (v : 0 < y) (r : 0 < N) :
    1 + (7:ℝ)/(6*N) ≤ (1+1/(3*x))*(1+1/(3*y)) := by
  have h : (1:ℝ)/(2*N) ≤ 1/(3*x) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 3*x ≤ 2*N))
  have j : (1:ℝ)/(2*N) ≤ 1/(3*y) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 3*y ≤ 2*N))
  have g (w : ℕ) (o : 0 < w) (q : 2*w ≤ N) : (2:ℝ)/(3*N) ≤ 1/(3*w) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 2*(3*w) ≤ 1*(3*N))
  have i : (7:ℝ)/(6*N) = 1/(2*N) + 2/(3*N) := by field_simp; ring
  have f : (0:ℝ) ≤ 1/(3*x)*(1/(3*y)) := by positivity
  rcases consecutive_size m a b e with l|l
  · linarith only [g x u l,j,f,i]
  linarith only [h,g y v l,f,i]

end
end ConjectureLab.Collatz.Increments
