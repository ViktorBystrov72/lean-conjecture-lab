module

public import ConjectureLab.CollatzIncrementAverages
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Change and variation of the inverse correction over a full period
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass SlopeLaw

def average (d : ℕ) : ℝ := (∑ z ∈ units d, correction d z) / 3^d

def spread (d : ℕ) : ℝ := (∑ z ∈ units (d+1), |diff d z|) / 3^(d+1)

theorem average_change (l : 0 < d) :
    3 * density d / 16 ≤ average (d+1) - average d ∧
    average (d+1) - average d ≤ density (d+1) / 3 := by
  have a := sum_le_sum (s:=units d) fun z u => (net l (mem_filter.mp u).2).1
  have b := sum_le_sum (s:=units d) fun z u => (net l (mem_filter.mp u).2).2
  rw [← sum_div,← mul_sum,sum_weights,sum_triples l,sum_diff l] at a
  rw [← sum_div,sum_triples l,sum_triples l,sum_weights,sum_diff l,pow_succ] at b
  rw [average,average,pow_succ]
  constructor
  · field_simp
    linarith only [a]
  field_simp
  linarith only [b]

theorem spread_bounds (l : 0 < d) :
    |average (d+1) - average d| ≤ spread d ∧
    spread d ≤ density (d+1) / 3 + density d / 16 := by
  have a := sum_le_sum (s:=units d) fun z u => variation l (mem_filter.mp u).2
  rw [sum_add_distrib,← sum_div,← sum_div,← mul_sum,sum_weights,
    sum_triples l,sum_triples l,sum_weights,pow_succ] at a
  have b := abs_sum_le_sum_abs (diff d) (units (d+1))
  rw [sum_diff l] at b
  have e : average (d+1) - average d =
      ((∑ w ∈ units (d+1), correction (d+1) w) - 3 * ∑ z ∈ units d, correction d z)
        / 3^(d+1) := by
    rw [average,average,pow_succ]
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ)<3^(d+1)),spread]
  refine ⟨div_le_div_of_nonneg_right b (by positivity),?_⟩
  rw [pow_succ,div_le_iff₀ (by positivity)]
  linarith only [a]

theorem spread_le (l : 0 < d) : spread d ≤ density d / 2 := by
  linarith only [(spread_bounds l).2,DyadicMin.antitone l (Nat.le_succ d),density_nonneg d]

theorem spread_bound (l : 0 < d) : spread d ≤ ((99/100:ℝ)^2)^d := by
  linarith only [spread_le l,DyadicMin.exponential l]

end
end ConjectureLab.Collatz.Increments
