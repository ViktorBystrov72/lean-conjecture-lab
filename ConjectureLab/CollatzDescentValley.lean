module

public import ConjectureLab.CollatzDescentStopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The minimum of the actual trajectory

Through time k the least visited value lies between the
starting value times the minimum slope and that product plus
k/3. On a block beginning at or above 2^k one also has a
multiplicative bound independent of k.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def valley : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => min (valley k x) (orbit shortcut (k+1) x)

theorem valley_le (h : i ≤ k) : valley k x ≤ orbit shortcut i x := by
  induction k with
  | zero => rw [show i = 0 by omega]; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl|a
    · exact min_le_right _ _
    exact min_le_of_left_le (ih (by omega))

theorem valley_hit (k x : ℕ) : ∃ i ≤ k, valley k x = orbit shortcut i x := by
  induction k with
  | zero => exact ⟨_,le_rfl,rfl⟩
  | succ k ih =>
    rw [valley]
    rcases le_total (valley k x) (orbit shortcut (k+1) x) with l|l
    · obtain ⟨i,b,e⟩ := ih
      exact ⟨i,by omega,(min_eq_left l).trans e⟩
    exact ⟨_,le_rfl,min_eq_right l⟩

theorem stays_valley : Stays k x ↔ x ≤ valley k x := by
  obtain ⟨i,h,e⟩ := valley_hit k x
  exact ⟨fun a => (a i h).trans_eq e.symm,fun a _ b => a.trans (valley_le b)⟩

theorem low_hit (k x : ℕ) : ∃ i ≤ k, low k x = Peaks.slope i x := by
  induction k with
  | zero => exact ⟨_,le_rfl,by simp⟩
  | succ k ih =>
    rw [low_succ]
    rcases le_total (low k x) (Peaks.slope (k+1) x) with l|l
    · obtain ⟨i,b,e⟩ := ih
      exact ⟨i,by omega,(min_eq_left l).trans e⟩
    exact ⟨_,le_rfl,min_eq_right l⟩

theorem valley_floor (k x : ℕ) : low k x * x ≤ (valley k x:ℝ) := by
  obtain ⟨i,h,e⟩ := valley_hit k x
  exact (mul_le_mul_of_nonneg_right (low_le h) (by positivity)).trans (slope_bound e.symm)

theorem valley_add (k x : ℕ) : (valley k x:ℝ) ≤ low k x * x + k/3 := by
  obtain ⟨i,h,e⟩ := low_hit k x
  have a := correction_charge (k := i) (x := x) (m := low k x)
    (fun j b => low_le (b.le.trans h))
  have l : (oddSteps i x:ℝ) ≤ k := by exact_mod_cast (oddSteps_le i x).trans h
  have v := endpoint i x
  rw [← e] at v
  linarith only [v,a,l,Nat.cast_le (α := ℝ) |>.mpr (valley_le (x := x) h)]

theorem valley_mul (h : 2^k ≤ x) : (valley k x:ℝ) ≤ 4/3 * (low k x * x) := by
  obtain ⟨i,b,e⟩ := low_hit k x
  have l : (2:ℝ)^i ≤ x := by exact_mod_cast (Nat.pow_le_pow_right (by decide) b).trans h
  have v := endpoint i x
  rw [← e] at v
  have a : correction i x ≤ x := by linarith only [correction_cap i x,l]
  linarith only [v,mul_le_mul_of_nonneg_left a (low_pos k x).le,
    Nat.cast_le (α := ℝ) |>.mpr (valley_le (x := x) b)]

end
end Descent
end ConjectureLab.Collatz
