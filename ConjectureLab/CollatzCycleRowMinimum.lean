module

public import ConjectureLab.CollatzCycleRowTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A linear cutoff for the least odd vertex

The total odd reciprocal sum controls the minimum directly.
A cycle missed by every depth in a dyadic tail must have an
odd vertex smaller than one third of its first tested depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem odd_count (p n : ℕ) :
    ((range p).filter fun i => orbit shortcut i n % 2 ≠ 0).card = oddSteps p n := by
  have part : ((range p).filter fun i => orbit shortcut i n % 2 ≠ 0).card =
      ∑ i ∈ range p, if orbit shortcut i n % 2 = 0 then 0 else 1 := by
    have e (y : ℕ) : (if y%2=0 then 0 else 1) = (if y%2≠0 then 1 else 0) := by
      split <;> simp_all
    simp_rw [e]
    rw [← sum_filter]
    simp
  rw [part]
  clear part
  induction p generalizing n with
  | zero => simp [oddSteps]
  | succ p ih =>
    rw [sum_range_succ',oddSteps]
    simp only [orbit]
    exact congrArg (fun v : ℕ => v + if n % 2 = 0 then 0 else 1) (ih (shortcut n))

theorem odds_card (h : Periods.Lap n p) : (odds n p).card = oddSteps p n := by
  rw [odds,vertices,filter_image,card_image_of_injOn (h.simple.mono (filter_subset _ _))]
  exact odd_count _ _

theorem minimum_le (h : Periods.Lap n p) (a : ∀ x ∈ odds n p, m ≤ x) (pm : 0 < m) :
    3*m ≤ depth p (oddSteps p n) := by
  have z : 3*gap p (oddSteps p n) ≤ (oddSteps p n:ℝ)/m := by
    apply (odd_charge h).trans
    calc
      _ ≤ ∑ _x ∈ odds n p, 1/(m:ℝ) := by
        apply sum_le_sum
        exact fun x hx => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast a x hx)
      _ = _ := by simp [odds_card h,div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity)] at z
  have e := mul_le_mul_of_nonneg_left (lap_bounds h.positive).1
    (by positivity : (0:ℝ) ≤ 3*m)
  have b := mul_le_mul_of_nonneg_right z
    (Nat.cast_nonneg (laps p (oddSteps p n)) : (0:ℝ) ≤ laps p (oddSteps p n))
  have l : 3*(m:ℝ) ≤ (oddSteps p n:ℝ)*laps p (oddSteps p n) := by linarith only [e,b]
  exact_mod_cast l

theorem small_vertex (h : Periods.Lap n p) :
    ∃ x ∈ odds n p, 3*x ≤ depth p (oddSteps p n) := by
  have pos := h.odd_pos
  rw [← odds_card h] at pos
  obtain ⟨x,m,l⟩ := exists_min_image (odds n p) id (card_pos.mp pos)
  exact ⟨x,m,minimum_le h l (h.vertex_pos (mem_filter.mp m).1)⟩

theorem depth_lt (h : Periods.Lap n p) (t : Test k) : depth p (oddSteps p n) < 2^k := by
  by_contra! l
  have a : k ≤ sample p (oddSteps p n) :=
    Nat.le_log_of_pow_le (by decide) l
  exact (t.bound _ a).not_ge (dyadic_score h)

theorem cutoffs (h : Periods.Lap n p) (t : Test k) :
    p < 2^(k+1) ∧ ∃ x ∈ odds n p, 3*x < 2^k := by
  have z := depth_lt h t
  obtain ⟨x,m,l⟩ := small_vertex h
  refine ⟨?_,x,m,l.trans_lt z⟩
  rw [pow_succ]
  have := time_bound h
  have := depth_ge h.positive
  omega

end
end CycleRows
end ConjectureLab.Collatz
