module

public import ConjectureLab.CollatzSlopeRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the normalized offsets

The geometric time weights and a square root give a tilt strictly
inside the convergence range. All estimates use finite partial
sums so that the recurrence can absorb the even extension.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def rate : ℝ := 12177/12851

theorem rate_pos : 0 < rate := by norm_num [rate]

theorem rate_lt : rate < 1 := by norm_num [rate]

def budget (d n : ℕ) := ∑ t ∈ range n, ticket d t * roots d t

def tilt (d n : ℕ) :=
  ∑ t ∈ range n, ticket d t * ((t.choose d : ℝ)*charge d t)

theorem tilt_eq (d n : ℕ) : tilt d n =
    (3/4:ℝ)*3^d/(71/41)^(d+1) * ∑ t ∈ range n, term (99/280) d t := by
  rw [tilt,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [term,show (99/280:ℝ) = 1/4*(99/70) by norm_num,mul_pow]
  unfold ticket charge
  ring

theorem tilt_le (d n : ℕ) : tilt d n ≤ 13*(1-rate)*rate^d := by
  rw [tilt_eq]
  apply (mul_le_mul_of_nonneg_left (partial_bound (by norm_num : (0:ℝ) ≤ 99/280)
    (by norm_num) d n) (by positivity : (0:ℝ) ≤ 3/4*3^d/(71/41)^(d+1))).trans
  calc
    _ = 8610/12851 * rate^d := by
      rw [normal,pow_succ,show rate = (3:ℝ)/(71/41)*(99/280/(1-99/280)) by norm_num [rate],
        mul_pow,div_pow (3:ℝ) (71/41)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [rate]) (pow_nonneg rate_pos.le d)

theorem budget_mono (d n : ℕ) : budget d n ≤ budget d (n+1) := by
  rw [budget,budget,sum_range_succ]
  exact le_add_of_nonneg_right (mul_nonneg (ticket_pos _ _).le (roots_nonneg _ _))

theorem budget_next (d n : ℕ) :
    budget (d+1) (n+1) ≤ budget (d+1) n/4 + 3/4*(budget d n + tilt d n) := by
  unfold budget tilt
  rw [sum_range_succ',roots_initial,mul_zero,add_zero,div_eq_mul_inv,sum_mul,
    ← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  apply (mul_le_mul_of_nonneg_left (roots_next d t) (ticket_pos (d+1) (t+1)).le).trans_eq
  unfold ticket
  rw [pow_succ,pow_succ (1/4:ℝ)]
  ring

theorem budget_bound (d n : ℕ) : budget d n ≤ 13*(1-rate^d) := by
  induction d with
  | zero => simp [budget,roots_zero]
  | succ d ih =>
    have h := (budget_mono (d+1) n).trans (budget_next d n)
    rw [pow_succ]
    linarith only [h,ih,tilt_le d n]

theorem budget_le (d n : ℕ) : budget d n ≤ 13 := by
  apply (budget_bound d n).trans
  linarith only [pow_nonneg rate_pos.le d]

end
end SlopeLaw
end ConjectureLab.Collatz
