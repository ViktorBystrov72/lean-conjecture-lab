module

public import ConjectureLab.CollatzMixedWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An interval estimate independent of the shift

The squared partial sums increase at every target. Each increment
has a period one third as long as the next, and their means are
bounded. Summing one period of error per increment therefore costs
a constant times the length of the final period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def sqSum (n y : ℕ) := sectionSum n y ^ 2

def delta (n y : ℕ) := sqSum (n+1) y - sqSum n y

theorem section_pos (n y : ℕ) : 0 < sectionSum n y :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => (best_pos _ _).le)

theorem delta_nonneg (n y : ℕ) : 0 ≤ delta n y := by
  rw [delta,sub_nonneg,sqSum,sqSum,section_next]
  exact pow_le_pow_left₀ (section_pos _ _).le (le_add_of_nonneg_right (best_pos y (n+1)).le) 2

theorem delta_reads (n : ℕ) : Reads (n+1) (delta n) := by
  intro x y u v h
  rw [delta,delta,sqSum,sqSum,sqSum,sqSum,section_reads (n+1) x y u v h,
    section_reads n x y u v (h.of_dvd (Nat.pow_dvd_pow 3 (Nat.le_succ n)))]

theorem delta_mean (n : ℕ) : expect (n+1) (delta n) = second (n+1) - second n := by
  rw [second_full (Nat.succ_pos _),second,expect,expect,expect,← sub_div,← sum_sub_distrib]
  rfl

theorem delta_window (n b m : ℕ) :
    |(window b m (sqSum (n+1)) - m*second (n+1)) -
      (window b m (sqSum n) - m*second n)| ≤ 3^(n+1)*(second (n+1)-second n) := by
  have h := (delta_reads n).discrepancy (Nat.succ_pos n) (delta_nonneg n) b m
  rw [delta_mean,show delta n = fun y => sqSum (n+1) y - sqSum n y from rfl,window_sub] at h
  rw [show window b m (sqSum (n+1)) - m*second (n+1) -
      (window b m (sqSum n) - m*second n) =
      window b m (sqSum (n+1)) - window b m (sqSum n) - m*(second (n+1)-second n) by ring]
  exact h

theorem zero_window (b m : ℕ) :
    |window b m (sqSum 0) - m*second 0| ≤ 3*second 0 := by
  have h : Reads 1 (sqSum 0) := by
    intro x y _ _ _
    simp [sqSum,sectionSum]
  rw [show second 0 = expect 1 (sqSum 0) from rfl]
  simpa only [pow_one] using h.discrepancy (by decide) (fun _ => sq_nonneg _) b m

theorem uniform_error :
    ∃ K : ℝ, 0 < K ∧ ∀ n b m : ℕ,
      |window b m (sqSum n) - m*second n| ≤ K*3^n := by
  obtain ⟨C,c⟩ := increments.bddAbove_range
  let B := max (max C (second 0)) 1
  have pc : C ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have p : second 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have pb : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨3*B,by positivity,fun n b m => ?_⟩
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact (zero_window b m).trans (mul_le_mul_of_nonneg_left p (by norm_num))
  | succ n ih =>
    have a : second (n+1) - second n ≤ B := (c (Set.mem_range_self n)).trans pc
    have h := (delta_window n b m).trans (mul_le_mul_of_nonneg_left a (by positivity))
    rw [abs_le] at h ih ⊢
    rw [pow_succ] at h ⊢
    constructor <;> linarith only [h,ih,mul_pos pb (by positivity : (0:ℝ) < 3^n)]

end
end MixedSlopes
end ConjectureLab.Collatz
