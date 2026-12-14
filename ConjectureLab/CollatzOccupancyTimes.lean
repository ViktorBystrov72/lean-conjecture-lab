module

public import ConjectureLab.CollatzOccupancyBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A time bound at each loss of width

A cut at the final time is always allowed. At other times
we cut only if the time is small relative to the width lost.
The number of eligible times then grows slower than rho^j.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def barrier (n : ℕ) := 1/(2:ℝ)^(n+2)
def times (k j : ℕ) := insert k (range ⌈(3/2:ℝ)^j⌉₊)

theorem barrier_pos (n : ℕ) : 0 < barrier n := by unfold barrier; positivity

theorem barrier_le (n : ℕ) : barrier n ≤ 1/4 := by
  change 1/(2:ℝ)^(n+2) ≤ 1/4
  apply one_div_le_one_div_of_le (by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem times_card (k j : ℕ) : ((times k j).card:ℝ) ≤ 3 * (3/2:ℝ)^j := by
  have a := card_insert_le k (range ⌈(3/2:ℝ)^j⌉₊)
  rw [card_range] at a
  have v : ((times k j).card:ℝ) ≤ ⌈(3/2:ℝ)^j⌉₊ + (1:ℝ) := by exact_mod_cast a
  have e := Nat.ceil_lt_add_one (show 0 ≤ (3/2:ℝ)^j by positivity)
  linarith only [v,e,one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 3/2)]

theorem low_hit (k x : ℕ) : ∃ i ≤ k, low k x = Peaks.slope i x := by
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    rw [low_succ]
    rcases le_total (low k x) (Peaks.slope (k+1) x) with h|h
    · obtain ⟨i,b,a⟩ := ih
      exact ⟨i,by omega,(min_eq_left h).trans a⟩
    exact ⟨_,le_rfl,min_eq_right h⟩

theorem small_band (h : Peaks.slope i x < barrier n) :
    ∃ j ≥ n, Band i j x := by
  apply band_of_small
  rw [barrier,lt_div_iff₀ (by positivity),pow_succ (2:ℝ) (n+1)] at h
  linarith only [h]

theorem early (b : Band i j x) (h : i ≤ k)
    (e : Peaks.slope i x * ((k:ℝ)+1)^2 < barrier n) : i ∈ times k j := by
  apply mem_insert_of_mem
  rw [mem_range,Nat.lt_ceil]
  by_contra! l
  have a : (2:ℝ)^j ≤ ((k:ℝ)+1)^2 := by
    have v : (3/2:ℝ)^j ≤ (k:ℝ)+1 := l.trans
      ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one))
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) v 2)
    rw [← pow_mul,mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have c := b.slope
  rw [pow_add] at c
  linarith only [c,mul_le_mul_of_nonneg_left a (Peaks.slope_pos i x).le,e,barrier_le n]

end
end Occupancy
end ConjectureLab.Collatz
