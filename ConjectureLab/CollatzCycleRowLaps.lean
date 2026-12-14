module

public import ConjectureLab.CollatzCycleRowInjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Keeping the slope of several complete laps

A return after k laps gives a lower bound at every smaller
odd count by monotonicity of the reciprocal normalized image.
The bound depends on the log gap of one lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem path_mul (a : Path p u x x) (k : ℕ) :
    Path (p*k) (u*k) x x := by
  induction k with
  | zero => simp [Partners.Path,orbit,oddSteps]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.join a

theorem loop_at (h : Periods.Lap n p) (hx : x ∈ vertices n p) :
    Path p (oddSteps p n) x x := by
  refine ⟨?_,h.same_counts hx⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact returns_after h.loop i

theorem gain_gap (p u k : ℕ) :
    gain (p*k) (u*k) = Real.exp (-(k:ℝ)*gap p u) := by
  have a : Real.log (gain (p*k) (u*k)) = -(k:ℝ)*gap p u := by
    rw [gain,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_mul,Nat.cast_mul,gap]
    ring
  rw [← a,Real.exp_log (gain_pos _ _)]

theorem lap_weight (h : Periods.Lap n p) (hx : x ∈ vertices n p)
    (le : d ≤ oddSteps p n*k) :
    Real.exp (-(k:ℝ)*gap p (oddSteps p n)) * (1/x) ≤ weight d x := by
  apply le_trans _ ((weight_strict (h.vertex_pos hx)).antitone le)
  rw [path_weight (path_mul (loop_at h hx) k),gain_gap,mul_one_div]

theorem odds_less (h : Periods.Lap n p) : (odds n p).card ≤ p := by
  calc
    _ ≤ (vertices n p).card := card_le_card (filter_subset _ _)
    _ = p := by rw [vertices,card_image_of_injOn h.simple,card_range]

theorem cheap_odds (h : Periods.Lap n p) (d : ℕ) :
    3*gap p (oddSteps p n) - p/(2:ℝ)^d ≤
      ∑ x ∈ (odds n p).filter (fun x => x < 2^d), 1/(x:ℝ) := by
  have a := odd_charge h
  let v (x : ℕ) := x < 2^d
  rw [← sum_filter_add_sum_filter_not _ v] at a
  have big : ∑ x ∈ (odds n p).filter (fun x => ¬ v x), 1/(x:ℝ) ≤ p/(2:ℝ)^d := by
    let s := (odds n p).filter (fun x => ¬ v x)
    calc
      _ ≤ ∑ _x ∈ s, 1/(2:ℝ)^d := by
        apply sum_le_sum
        intro x hx
        have z : 2^d ≤ x := le_of_not_gt (mem_filter.mp hx).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast z)
      _ = (s.card:ℝ)/2^d := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right
        (by exact_mod_cast (card_le_card (filter_subset _ _)).trans (odds_less h)) (by positivity)
  exact sub_le_iff_le_add.mpr (a.trans (add_le_add le_rfl big))

def smallOdds (n p d : ℕ) := (odds n p).filter (fun x => x < 2^d)

def subtotal (n p d : ℕ) := ∑ x ∈ smallOdds n p d, weight d x

theorem subtotal_laps (h : Periods.Lap n p) (le : d ≤ oddSteps p n*k) :
    Real.exp (-(k:ℝ)*gap p (oddSteps p n)) *
      (3*gap p (oddSteps p n) - p/(2:ℝ)^d) ≤ subtotal n p d := by
  apply (mul_le_mul_of_nonneg_left (cheap_odds h d) (Real.exp_pos _).le).trans
  rw [mul_sum]
  exact sum_le_sum fun x hx => lap_weight h (mem_filter.mp (mem_filter.mp hx).1).1 le

theorem small_properties (h : Periods.Lap n p) (hx : x ∈ smallOdds n p d) :
    x ∈ periodicPoints ∧ x%2≠0 ∧ x < 2^d := by
  obtain ⟨o,l⟩ := mem_filter.mp hx
  obtain ⟨v,e⟩ := mem_filter.mp o
  exact ⟨h.sub v,e,l⟩

theorem subtotal_le_row (h : Periods.Lap n p) (pd : 0 < d) :
    subtotal n p d ≤ row d :=
  sum_in_row pd (fun _ hx => small_properties h hx)

theorem row_from_laps (h : Periods.Lap n p) (pd : 0 < d) (le : d ≤ oddSteps p n*k) :
    Real.exp (-(k:ℝ)*gap p (oddSteps p n)) *
      (3*gap p (oddSteps p n) - p/(2:ℝ)^d) ≤ row d :=
  (subtotal_laps h le).trans (subtotal_le_row h pd)

end
end CycleRows
end ConjectureLab.Collatz
