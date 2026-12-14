module

public import ConjectureLab.CollatzFluxExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The smallest slope in an initial segment

The slope path up to time k depends only on the starting
residue modulo 2^k. Its two extensions keep all those slopes
and take the two possible last multipliers in opposite order.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def low : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, x => min (low k x) (slope (k+1) x)

@[simp] theorem low_zero (x : ℕ) : low 0 x = 1 := rfl

theorem low_succ (k x : ℕ) : low (k+1) x = min (low k x) (slope (k+1) x) := rfl

theorem low_pos (k x : ℕ) : 0 < low k x := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih => exact lt_min ih (slope_pos _ _)

theorem low_le (h : i ≤ k) : low k x ≤ slope i x := by
  induction k with
  | zero => rw [show i = 0 by omega,low_zero,slope_zero]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl|a
    · exact min_le_right _ _
    exact min_le_of_left_le (ih (by omega))

theorem le_low (h : ∀ i ≤ k, m ≤ slope i x) : m ≤ low k x := by
  induction k with
  | zero => simpa using h 0 le_rfl
  | succ k ih => exact le_min (ih fun i a => h i (by omega)) (h _ le_rfl)

theorem low_le_one (k x : ℕ) : low k x ≤ 1 := by
  simpa only [slope_zero] using low_le (x := x) (Nat.zero_le k)

theorem slope_lift (h : i ≤ k) (x z : ℕ) : slope i (2^k*z+x) = slope i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,mul_assoc,Peaks.slope,oddSteps_affine]
  rfl

theorem low_lift (k x z : ℕ) : low k (2^k*z+x) = low k x := by
  apply le_antisymm
  · exact le_low fun i h => (low_le h).trans_eq (slope_lift h x z)
  exact le_low fun i h => (low_le h).trans_eq (slope_lift h x z).symm

theorem low_mod (k x : ℕ) : low k (x%2^k) = low k x := by
  simpa only [Nat.div_add_mod] using (low_lift k (x%2^k) (x/2^k)).symm

theorem pair (k x : ℕ) (f : ℝ → ℝ) :
    f (slope (k+1) x) + f (slope (k+1) (2^k+x)) =
      f (slope k x * (1/2)) + f (slope k x * (3/2)) := by
  have e : 3^oddSteps k x % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [slope_add,slope_add k 1 (2^k+x),← Nat.mul_one (2^k),slope_lift le_rfl,
    orbit_shortcut_affine,Nat.mul_one]
  have u (y : ℕ) : slope 1 y = if y%2 = 0 then 1/2 else 3/2 := by
    simp only [Peaks.slope,InverseMass.gain,oddSteps]
    split <;> norm_num
  rw [u,u]
  split <;> split <;> first | rfl | exact add_comm _ _ | omega

end
end Descent
end ConjectureLab.Collatz
