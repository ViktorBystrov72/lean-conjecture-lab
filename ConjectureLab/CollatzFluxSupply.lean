module

public import ConjectureLab.CollatzPeakObstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A unit of mass at time zero

At each positive start x put 1/(x(x+1)). Each path ending at y
carries this same function of y times the square of its slope.
The local factor is strictly below one for both parities.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

def supply (x : ℕ) : ℝ := 1 / ((x:ℝ)*(x+1))

@[simp] theorem supply_zero : supply 0 = 0 := by norm_num [supply]

theorem supply_nonneg (x : ℕ) : 0 ≤ supply x := by unfold supply; positivity

theorem supply_pos (hx : 0 < x) : 0 < supply x := by unfold supply; positivity

theorem supply_sum : HasSum supply 1 := by
  rw [← hasSum_nat_add_iff' 1, sum_range_one, supply_zero, sub_zero]
  let u := fun i : ℕ => (1:ℝ)/(i+1)
  have h : (fun n => supply (n+1)) = fun n => u n - u (n+1) := by
    funext n
    unfold supply u
    push_cast
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => supply_nonneg (i+1)),h]
  simp only [sum_range_sub', show u 0 = 1 by norm_num [u]]
  simpa only [sub_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat
    (𝕜 := ℝ)).const_sub (1:ℝ)

def discount (x : ℕ) : ℝ := slope 1 x ^ 2 * supply (shortcut x) / supply x

theorem discount_nonneg (x : ℕ) : 0 ≤ discount x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (supply_nonneg _)) (supply_nonneg _)

theorem even_rule (x : ℕ) : shortcut (2*x) = x ∧ slope 1 (2*x) = 1/2 := by
  simp [shortcut,Peaks.slope,oddSteps,InverseMass.gain]

theorem odd_rule (x : ℕ) : shortcut (2*x+1) = 3*x+2 ∧ slope 1 (2*x+1) = 3/2 := by
  simp [shortcut,Peaks.slope,oddSteps,InverseMass.gain]
  omega

theorem discount_exact (hx : 0 < x) :
    discount x = 1-1/(2*(shortcut x:ℝ) + if x%2 = 0 then 2 else 0) := by
  rcases Nat.even_or_odd x with ⟨n,h⟩ | ⟨n,h⟩
  · rw [← two_mul] at h
    subst x
    have hn : 0 < n := by omega
    rw [discount,(even_rule _).1,(even_rule _).2,ite_eq_left (by omega : 2*n%2 = 0)]
    unfold supply
    push_cast
    field_simp
    ring
  · subst x
    rw [discount,(odd_rule _).1,(odd_rule _).2,ite_eq_right (by omega : (2*n+1)%2 ≠ 0)]
    unfold supply
    push_cast
    field_simp
    ring

theorem discount_lt (x : ℕ) : discount x < 1 := by
  rcases eq_or_ne x 0 with rfl|h
  · simp [discount]
  have hx := Nat.pos_of_ne_zero h
  have hy := shortcut_positive hx 1
  change 0 < shortcut x at hy
  rw [discount_exact hx]
  apply sub_lt_self
  split <;> positivity

end
end Flux
end ConjectureLab.Collatz
