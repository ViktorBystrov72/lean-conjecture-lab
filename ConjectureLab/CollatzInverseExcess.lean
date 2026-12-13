module

public import ConjectureLab.CollatzInverseMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The affine term and the mass on a positive cycle

Subtract the empty path and three times the current integer.
Along any path from a target prime to three, the resulting excess
at the end is at least the initial excess times the path slope.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def excess (y : ℕ) : ℝ := total y - 1 - 3*(y : ℝ)

theorem tail_sum (unit : ¬3 ∣ y) :
    ∑' i, best y (i+1) = total y - 1 := by
  rw [total,(converges unit).tsum_eq_zero_add,best_zero]
  ring

theorem unit_next (unit : ¬3 ∣ y) : ¬3 ∣ shortcut y := by
  rw [shortcut]
  split <;> omega

theorem unit_orbit (unit : ¬3 ∣ y) (t : ℕ) : ¬3 ∣ orbit shortcut t y := by
  induction t generalizing y with
  | zero => exact unit
  | succ t ih => exact ih (unit_next unit)

theorem total_path (unit : ¬3 ∣ x) (h : Path t b x y) :
    (∑ i ∈ range b, best y i) + total x * gain t b ≤ total y := by
  have target : ¬3 ∣ y := h.1 ▸ unit_orbit unit t
  have s : Summable fun i => best y (i+b) := (summable_nat_add_iff b).mpr (converges target)
  have h₁ := ((converges unit).mul_right (gain t b)).tsum_le_tsum (transport unit h) s
  rw [(converges unit).tsum_mul_right] at h₁
  conv_rhs => rw [total,← (converges target).sum_add_tsum_nat_add b]
  exact add_le_add le_rfl h₁

theorem even_mass (unit : ¬3 ∣ x) (e : x % 2 = 0) :
    (total x - 1) / 2 ≤ total (shortcut x) - 1 := by
  have p : Path 1 0 x (shortcut x) := ⟨rfl,by simp [oddSteps,e]⟩
  have a : Summable fun i => best x (i+1) := (summable_nat_add_iff 1).mpr (converges unit)
  have b : Summable fun i => best (shortcut x) (i+1) :=
    (summable_nat_add_iff 1).mpr (converges (unit_next unit))
  have q := (a.mul_right (gain 1 0)).tsum_le_tsum (fun i => transport unit p (i+1)) b
  rw [a.tsum_mul_right,tail_sum unit,tail_sum (unit_next unit)] at q
  simpa [gain,div_eq_mul_inv] using q

theorem excess_next (unit : ¬3 ∣ x) :
    excess x * gain 1 (oddSteps 1 x) ≤ excess (shortcut x) := by
  by_cases e : x%2=0
  · have a : 2*(shortcut x : ℝ) = (x : ℝ) := by
      exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x=x)
    have c : oddSteps 1 x = 0 := by simp [oddSteps,e]
    rw [c,excess,excess,gain]
    norm_num
    linarith only [a,even_mass unit e]
  · have c : oddSteps 1 x = 1 := by simp [oddSteps,e]
    have a : 2*(shortcut x : ℝ) = 3*x+1 := by
      exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x=3*x+1)
    have q := total_path unit (show Path 1 1 x (shortcut x) from ⟨rfl,c⟩)
    rw [c,excess,excess,gain]
    norm_num [gain] at q ⊢
    linarith only [a,q]

theorem excess_path (unit : ¬3 ∣ x) (h : Path t d x y) :
    excess x * gain t d ≤ excess y := by
  obtain ⟨rfl,rfl⟩ := h
  induction t generalizing x with
  | zero => simp [orbit,gain,oddSteps]
  | succ t ih =>
    rw [Nat.add_comm t 1,oddSteps_add,shortcut_orbit_add,gain_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (excess_next unit) (gain_pos _ _).le).trans
      (ih (unit_next unit))

/-- A necessary condition at every point of any positive cycle. -/
theorem cycle_mass (unit : ¬3 ∣ y) (per : y ∈ Periods.periodicPoints) :
    3*(y : ℝ)+1 ≤ total y := by
  obtain ⟨p,u,c⟩ := has_circuit per
  have h := excess_path unit c.path
  have nn : 0 ≤ excess y := by
    by_contra! neg
    exact h.not_gt (by simpa using mul_lt_mul_of_neg_left (c.below unit) neg)
  unfold excess at nn
  linarith

end
end InverseMass
end ConjectureLab.Collatz
