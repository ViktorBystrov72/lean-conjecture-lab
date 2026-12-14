module

public import ConjectureLab.CollatzOccupancyRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dyadic classes of a contracting prefix

At fixed time a factor-of-two range for the slope determines
the odd count because two different powers of three differ
by a factor of at least three.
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

structure Band (i j x : ℕ) : Prop where
  upper : 2^(j+1) * 3^oddSteps i x < 2^i
  lower : 2^i ≤ 2^(j+2) * 3^oddSteps i x

theorem Band.short (a : Band i j x) : j+1 < i := by
  have h : 2^(j+1) < 2^i := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) a.upper
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

theorem Band.slope (a : Band i j x) : 1 ≤ (2:ℝ)^(j+2) * Peaks.slope i x := by
  rw [Peaks.slope,InverseMass.gain,← mul_div_assoc,one_le_div (by positivity)]
  exact_mod_cast a.lower

theorem Band.no_lt (a : Band i j x) (b : Band i j y) : ¬ oddSteps i x < oddSteps i y := by
  intro h
  have f := Nat.mul_le_mul_left (2^(j+1)) (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  rw [pow_succ 3,← mul_assoc] at f
  have g := a.lower
  rw [pow_succ (2:ℕ) (j+1),mul_right_comm] at g
  have := b.upper
  omega

theorem Band.same (a : Band i j x) (b : Band i j y) : oddSteps i x = oddSteps i y :=
  le_antisymm (le_of_not_gt (b.no_lt a)) (le_of_not_gt (a.no_lt b))

theorem band_of_small (e : (2:ℝ)^(n+1) * Peaks.slope i x < 1) :
    ∃ j ≥ n, Band i j x := by
  rw [Peaks.slope,InverseMass.gain,← mul_div_assoc,div_lt_one (by positivity)] at e
  have b : 2^(n+1) * 3^oddSteps i x < 2^i := by exact_mod_cast e
  let s := (range i).filter fun j => 2^(j+1) * 3^oddSteps i x < 2^i
  have short (j : ℕ) (a : 2^(j+1) * 3^oddSteps i x < 2^i) : j < i := by
    have f := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans_lt a)
    omega
  have g : n ∈ s := mem_filter.mpr ⟨mem_range.mpr (short n b),b⟩
  have p : s.Nonempty := ⟨n,g⟩
  let j := s.max' p
  refine ⟨j,le_max' _ _ g,(mem_filter.mp (max'_mem s p)).2,?_⟩
  by_contra! h
  have l : j+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (short _ h),h⟩
  exact Nat.not_succ_le_self j (le_max' _ _ l)

end
end Occupancy
end ConjectureLab.Collatz
