module

public import ConjectureLab.CollatzClassCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summability of the weights of primitive classes

The maximal solution to the balance equations is constant on each
class. Between successive primitive classes its ratio is determined
by the edge label. Its sum over distinct classes is finite even with
the first power in place of the square needed for all integers.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m i j k t d x y : ℕ} {a b : ℕ → ℕ}

theorem Same.weight (e : Same x y) (px : 0 < x) :
    survival x = survival y := by
  obtain ⟨r,h⟩ := e.together px
  have p := survival_balance.iterate x r
  have q := survival_balance.iterate y r
  rw [h.1,h.2,← q] at p
  exact mul_left_cancel₀ (by positivity) p

theorem scale_weight (k n : ℕ) :
    (2:ℝ)^k * survival (2^k*n) = survival n := by
  have h := survival_balance.iterate (2^k*n) k
  rw [(halves k n).1,(halves k n).2] at h
  simpa using h

theorem iter_weight (pn : 0 < n) (d : ℕ) :
    (3:ℝ)^d * survival (orbit grow d n) = survival n := by
  obtain ⟨t,h⟩ := odd_clock pn d
  subst d
  rw [restore]
  have a := survival_balance.iterate n t
  simp only [pow_one] at a
  apply mul_left_cancel₀ (show (2:ℝ)^t ≠ 0 by positivity)
  rw [mul_left_comm,scale_weight,a]

theorem Core.weight (pn : 0 < n) (c : Core n d k x) :
    survival x = (2:ℝ)^k/3^d * survival n := by
  rw [← scale_weight k x,← c.eq.weight (positive pn d)]
  conv_rhs => rw [← iter_weight pn d]
  field_simp

theorem Edge.weight (c : Edge x k y) :
    survival y = (2:ℝ)^k/3 * survival x := by
  have h : Core x 1 k y := ⟨c.dst,c.eq⟩
  simpa using h.weight c.src.pos

/-- One entry per class is enough for summability of the first power. -/
theorem Separated.weights (h : Separated a) (pos : ∀ j, 0 < a j) :
    Summable (fun j => survival (a j)) :=
  Summable.of_nonneg_of_le (fun _ => (survival_bounds _).1)
    (fun _ => (survival_bounds _).2) (h.summable pos)

theorem separated_forward (pn : 0 < n) (inj : InjectiveOrbit n)
    (c : ∀ j, Core n j (b j) (a j)) : Separated a :=
  fun {i j} h => (c i).separate pn inj (c j) h

/-- Even after removing every available initial halving at each
depth, the reciprocal scales are summable. -/
theorem forward_sum (pn : 0 < n) (inj : InjectiveOrbit n)
    (c : ∀ j, Core n j (b j) (a j)) :
    Summable (fun j => (2:ℝ)^(b j)/3^j) := by
  have pos := (survival_positive_iff pn).mpr inj
  have h := (separated_forward pn inj c).weights (fun j => (c j).prim.pos)
  apply (h.mul_right (survival n)⁻¹).congr
  intro j
  rw [(c j).weight pn,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]

end
end Savings
end ConjectureLab.Collatz
