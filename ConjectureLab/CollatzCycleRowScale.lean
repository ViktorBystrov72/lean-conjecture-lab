module

public import ConjectureLab.CollatzCycleRowLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing a number of laps from a logarithmic gap

Take the least positive lap count whose total log gap reaches
one. The earlier logarithm certificates give explicit upper
bounds on the resulting odd depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def laps (p u : ℕ) := ⌈1 / gap p u⌉₊

def depth (p u : ℕ) := u * laps p u

theorem lap_bounds (a : 0 < gap p u) :
    1 ≤ (laps p u:ℝ)*gap p u ∧ (laps p u:ℝ)*gap p u < 1 + gap p u := by
  refine ⟨(div_le_iff₀ a).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right
    (Nat.ceil_lt_add_one (show 0 ≤ 1 / gap p u by positivity)) a
  rw [add_mul,div_mul_cancel₀ _ a.ne',one_mul] at h
  exact h

theorem laps_pos (a : 0 < gap p u) : 0 < laps p u :=
  Nat.ceil_pos.mpr (by positivity)

theorem depth_ge (a : 0 < gap p u) : u ≤ depth p u :=
  Nat.le_mul_of_pos_right _ (laps_pos a)

theorem depth_pos (h : Periods.Lap n p) : 0 < depth p (oddSteps p n) :=
  h.odd_pos.trans_le (depth_ge h.positive)

theorem laps_le (pp : 0 < p) (a : 0 < gap p u) : laps p u ≤ 16*p^15 := by
  apply Nat.ceil_le.mpr
  rw [div_le_iff₀ a]
  push_cast
  have b := LogTwoThree.uniform_bound pp u
  change 1 ≤ 16*(p:ℝ)^15 * |gap p u| at b
  rwa [abs_of_pos a] at b

theorem depth_le (h : Periods.Lap n p) : depth p (oddSteps p n) ≤ 16*p^16 := by
  apply (Nat.mul_le_mul (oddSteps_le _ _) (laps_le h.long h.positive)).trans
  rw [pow_succ p 15]
  exact le_of_eq (by ring)

set_option exponentiation.threshold 3000 in
theorem laps_finite (pp : 0 < p) (a : 0 < gap p u) (hi : p < 2^2049) :
    laps p u ^ 2 ≤ 289*p^3 := by
  have b := LogTwoThree.finite_bound pp hi u
  change 1 ≤ 256*(p:ℝ)^3*|gap p u|^2 at b
  rw [abs_of_pos a] at b
  have r : (1/gap p u)^2 ≤ 256*(p:ℝ)^3 := by
    rwa [div_pow,one_pow,div_le_iff₀ (by positivity)]
  have g : (1:ℝ) ≤ (p:ℝ)^3 := one_le_pow₀ (by exact_mod_cast pp)
  have q : (laps p u:ℝ) ≤ 1/gap p u+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/gap p u)).le
  have v : 1/gap p u ≤ 16*(p:ℝ)^3 := by
    nlinarith only [sq_nonneg (1/gap p u-16),r,g]
  have z := pow_le_pow_left₀ (by positivity) q 2
  have y : (laps p u:ℝ)^2 ≤ 289*(p:ℝ)^3 := by
    nlinarith only [z,v,g,r]
  exact_mod_cast y

set_option exponentiation.threshold 3000 in
theorem depth_finite (h : Periods.Lap n p) (hi : p < 2^2049) :
    depth p (oddSteps p n)^2 ≤ 289*p^5 := by
  rw [depth,mul_pow]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (oddSteps_le _ _) 2)
    (laps_finite h.long h.positive hi)).trans
  exact le_of_eq (by ring)

end
end CycleRows
end ConjectureLab.Collatz
