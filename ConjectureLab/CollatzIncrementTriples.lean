module

public import ConjectureLab.CollatzIncrementTernary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the net change, total variation and surviving mass in each triple
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

def triple (d z : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range 3, f (3^d*i+z)

def weight (d z : ℕ) := gain (time d z) d

theorem next_weight (d z : ℕ) : gain (time (d+1) z) d = weight (d+1) z / 3 := by
  rw [weight,gain,gain,pow_succ]
  ring

theorem net (l : 0 < d) (u : ¬3 ∣ z) :
    9 * weight d z / 16 ≤ triple d z (diff d) ∧
      triple d z (diff d) ≤ triple d z (weight (d+1)) / 3 := by
  obtain ⟨y,p⟩ := opt_at l u
  unfold triple
  constructor
  · have a := sum_le_sum (s:=range 3) fun i _ => (lift_bounds l p i).1
    have b := bonuses (fun v => weight d z * v / 16) (time d z) y
    unfold weight at b ⊢
    rw [b] at a
    linarith only [a]
  rw [sum_div]
  exact sum_le_sum fun i _ => (lift_bounds l p i).2.trans_eq (next_weight _ _)

theorem variation (l : 0 < d) (u : ¬3 ∣ z) :
    triple d z (fun w => |diff d w|) ≤
      triple d z (weight (d+1)) / 3 + 3 * weight d z / 16 := by
  obtain ⟨y,p⟩ := opt_at l u
  let f := fun v : ℝ => max 0 (-(weight d z * v / 16))
  have e : f (-3) + f 4 + f 8 = 3 * weight d z / 16 := by
    have b : 0 < weight d z := gain_pos _ _
    unfold f
    rw [max_eq_right (by linarith),max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  unfold triple
  rw [← e,← bonuses f (time d z) y,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i _ => abs_le.mpr ⟨?_,?_⟩
  · have a := (lift_bounds l p i).1
    rw [← next_weight]
    unfold f weight
    linarith only [a,(gain_pos (time (d+1) (3^d*i+z)) d),
      le_max_right (0:ℝ) (-(gain (time d z) d * bonus (2^(time d z)*i+y) / 16))]
  rw [← next_weight]
  exact (lift_bounds l p i).2.trans (le_add_of_nonneg_right (le_max_left _ _))

theorem growth (l : 0 < d) (u : ¬3 ∣ z) :
    9 * weight d z / 4 < triple d z (weight (d+1)) := by
  obtain ⟨y,p⟩ := opt_at l u
  let f := fun v : ℝ => max 0 (3 * (weight d z * v / 16))
  have e : f (-3) + f 4 + f 8 = 9 * weight d z / 4 := by
    have b : 0 < weight d z := gain_pos _ _
    unfold f
    rw [max_eq_left (by linarith),max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  have h : ∃ i ∈ range 3, bonus (2^(time d z)*i+y) = -3 := by
    by_contra! b
    have a := bonuses (fun v => if v = -3 then (1:ℝ) else 0) (time d z) y
    rw [sum_eq_zero (fun i hi => ite_eq_right (b i hi))] at a
    norm_num at a
  rw [← e,← bonuses f (time d z) y,triple]
  apply sum_lt_sum
  · intro i _
    refine max_le (gain_pos _ _).le ?_
    obtain ⟨a,b⟩ := lift_bounds l p i
    rw [next_weight] at b
    unfold weight at b ⊢
    linarith only [a,b]
  obtain ⟨i,w,h⟩ := h
  refine ⟨i,w,?_⟩
  rw [h,show f (-3) = 0 from max_eq_left (by have : 0 < weight d z := gain_pos _ _; linarith)]
  exact gain_pos _ _

end
end ConjectureLab.Collatz.Increments
