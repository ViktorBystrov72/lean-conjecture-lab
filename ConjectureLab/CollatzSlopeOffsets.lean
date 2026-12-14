module

public import ConjectureLab.CollatzSlopePrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Extending the normalized affine offset

The two lifts of a binary block have identical offset and opposite
final parities. One more step adds a known term on just one lift.
Its square root admits a convenient rational majorant.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem error_lift (t q x : ℕ) :
    error t (2^t*q+x) = error t x := by
  simp only [error,Partners.height,oddSteps_affine,orbit_shortcut_affine,Nat.cast_add,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  ring

theorem error_even (e : orbit shortcut t x % 2 = 0) :
    error (t+1) x = error t x := by
  have a : 2*(shortcut (orbit shortcut t x) : ℝ) = (orbit shortcut t x : ℝ) := by
    exact_mod_cast (by simp [shortcut,e]; omega :
      2*shortcut (orbit shortcut t x)=orbit shortcut t x)
  rw [error,error,Partners.height,Partners.height,shortcut_orbit_add t 1,oddSteps_add t 1]
  simp only [oddSteps,orbit,e,ite_true,Nat.add_zero,pow_succ,mul_assoc,a]

theorem error_odd (e : orbit shortcut t x % 2 ≠ 0) :
    error (t+1) x = error t x + (2:ℝ)^t/3^(oddSteps t x+1) := by
  have a : 2*(shortcut (orbit shortcut t x) : ℝ) = 3*orbit shortcut t x+1 := by
    exact_mod_cast (by simp [shortcut,e]; omega :
      2*shortcut (orbit shortcut t x)=3*orbit shortcut t x+1)
  rw [error,error,Partners.height,Partners.height,shortcut_orbit_add t 1,oddSteps_add t 1]
  simp only [oddSteps,orbit,ite_eq_right e,Nat.zero_add,pow_succ,mul_assoc,a]
  ring

theorem error_zero (h : oddSteps t x = 0) : error t x = 0 := by
  induction t with
  | zero => simp [error,Partners.height,orbit,oddSteps]
  | succ t ih =>
    rw [oddSteps_add t 1] at h
    simp only [oddSteps,Nat.zero_add] at h
    rw [error_even (by split at h <;> omega)]
    apply ih
    omega

def charge (d t : ℕ) : ℝ := (99/70:ℝ)^t/(71/41:ℝ)^(d+1)

theorem charge_pos (d t : ℕ) : 0 < charge d t := by unfold charge; positivity

theorem charge_sq (d t : ℕ) : (2:ℝ)^t/3^(d+1) ≤ charge d t ^ 2 := by
  unfold charge
  rw [div_pow,← pow_mul,Nat.mul_comm t,pow_mul,
    ← pow_mul (71/41:ℝ),Nat.mul_comm (d+1),pow_mul]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (2:ℝ) ≤ (99/70)^2) t) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) (by norm_num) _)

theorem root_step (x t : ℕ) (e : orbit shortcut t x % 2 ≠ 0) :
    Real.sqrt (error (t+1) x) ≤ Real.sqrt (error t x) + charge (oddSteps t x) t := by
  have c := (charge_pos (oddSteps t x) t).le
  rw [error_odd e, Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg _) c,?_⟩
  nlinarith only [Real.sq_sqrt (error_nonneg t x),charge_sq (oddSteps t x) t,
    mul_nonneg (Real.sqrt_nonneg (error t x)) c]

end
end SlopeLaw
end ConjectureLab.Collatz
