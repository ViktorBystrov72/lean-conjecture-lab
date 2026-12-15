module

public import ConjectureLab.CollatzIncrementReverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accumulating a guaranteed correction over pairs of odd inputs
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def factor (N : ℕ) : ℝ := 1 + 7/(6*N)

theorem factor_pos (N : ℕ) : 0 < factor N := by unfold factor; positivity

theorem odd_factor (u : 0 < x) (h : 3*x+1 = 2^k*y) :
    gain k 1 * x * (1+1/(3*x)) = y := by
  have e : 3*(x:ℝ)+1 = 2^k*y := by exact_mod_cast h
  rw [gain,pow_one]
  field_simp
  linarith only [e]

theorem Top.two (c : Top n p N) (b : z ∈ vertices n p) :
    ∃ x ∈ vertices n p, ∃ t, Path t 2 x z ∧ gain t 2 * x * factor N ≤ z := by
  obtain ⟨y,f,i,l,e,g⟩ := c.previous b
  obtain ⟨x,a,k,m,h,w⟩ := c.previous f
  have u := c.lap.vertex_pos a
  have v := c.lap.vertex_pos f
  refine ⟨x,a,k+i,(gap_path m h).join (gap_path l e),?_⟩
  calc
    _ ≤ gain (k+i) 2 * x * ((1+1/(3*x))*(1+1/(3*y))) :=
      mul_le_mul_of_nonneg_left (pair_cost m h w g u v c.positive)
        (mul_nonneg (gain_pos _ _).le (by positivity))
    _ = gain i 1 * (gain k 1 * x * (1+1/(3*x))) * (1+1/(3*y)) := by
      rw [gain_add k 1 i 1]; ring
    _ = z := by rw [odd_factor u h,odd_factor v e]

theorem Top.segment (c : Top n p N) (b : z ∈ vertices n p) (j : ℕ) :
    ∃ x ∈ vertices n p, ∃ t, Path t (2*j) x z ∧ gain t (2*j) * x * factor N ^ j ≤ z := by
  induction j generalizing z with
  | zero => exact ⟨z,b,0,by simp [Partners.Path,orbit,oddSteps],by simp [gain]⟩
  | succ j ih =>
    obtain ⟨y,a,k,q,s⟩ := c.two b
    obtain ⟨x,h,t,v,f⟩ := ih a
    rw [Nat.mul_succ]
    refine ⟨x,h,t+k,v.join q,?_⟩
    rw [gain_add,pow_succ]
    calc
      _ = gain k 2 * (gain t (2*j) * x * factor N ^ j) * factor N := by ring
      _ ≤ gain k 2 * y * factor N := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left f (gain_pos _ _).le) (factor_pos _).le
      _ ≤ _ := s

end
end ConjectureLab.Collatz.Increments
