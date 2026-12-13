module

public import ConjectureLab.CollatzMarkerCriteria
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Charging the discrepancy to the actual odd inputs

The lower bound on the inputs is used only on the initial stretch
of true shortcut steps. The discrepancy bound is linear in the
number of odd inputs and keeps the exact two powers.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {x m k i p u l y : ℕ}

theorem segment_charge (high : ∀ i < k, m ≤ orbit shortcut i x) :
    (3*m+1) * (2^k * orbit shortcut k x) ≤
    (3*m+1) * (3^oddSteps k x * x) + oddSteps k x * (2^k * orbit shortcut k x) := by
  induction k with
  | zero => simp [orbit,oddSteps]
  | succ k ih =>
    have prev := ih (fun i lt => high i (by omega))
    let z := orbit shortcut k x
    have lo : m ≤ z := high k (by omega)
    rw [shortcut_orbit_add,oddSteps_add]
    change (3*m+1)*(2^(k+1)*shortcut z) ≤
      (3*m+1)*(3^(oddSteps k x+oddSteps 1 z)*x) +
        (oddSteps k x+oddSteps 1 z)*(2^(k+1)*shortcut z)
    by_cases he : z%2 = 0
    · have a : 2*shortcut z = z := by simp [shortcut,he]; omega
      rw [pow_succ,Nat.mul_assoc (2^k),a,show oddSteps 1 z = 0 by simp [oddSteps,he],
        Nat.add_zero]
      exact prev
    · have a : 2*shortcut z = 3*z+1 := by simp [shortcut,he]; omega
      rw [pow_succ,Nat.mul_assoc (2^k),a,show oddSteps 1 z = 1 by simp [oddSteps,he],pow_succ]
      change (3*m+1) * (2^k * z) ≤
        (3*m+1) * (3^oddSteps k x * x) + oddSteps k x * (2^k * z) at prev
      have h := Nat.mul_le_mul_left (2^k) lo
      have v := Nat.zero_le (oddSteps k x * 2^k)
      nlinarith only [h,prev,v]

def gap (p u : ℕ) := 2^p - 3^u

theorem Return.discrepancy (a : Return p u x k l y) : 2^p*x < 2^k*y := by
  rw [← a.length,pow_add,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left a.low (Nat.two_pow_pos _)

theorem Return.charge (a : Return p u x k l y) (lo : 3^u < 2^p)
    (high : ∀ i < k, m ≤ orbit shortcut i x) :
    (3*m+1)*gap p u < u*2^p := by
  have estimate := segment_charge high
  rw [a.segment.1,a.segment.2] at estimate
  have g : gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
  have b := Nat.mul_le_mul_right (2^p) estimate
  have e := Nat.mul_lt_mul_of_pos_right a.discrepancy
    (show 0 < (3*m+1)*3^u by positivity)
  apply Nat.lt_of_mul_lt_mul_right (a := 2^k*y)
  have z := congrArg (fun j => (3*m+1)*j*(2^k*y)) g
  nlinarith only [e,b,z]

theorem Return.below (a : Return p u x k l y) (lo : 3^u < 2^p)
    (high : ∀ i < k, m ≤ orbit shortcut i x) :
    m ≤ u*2^p/(3*gap p u) := by
  have pg : 0 < gap p u := Nat.sub_pos_of_lt lo
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  nlinarith only [a.charge lo high,pg]


end
end Markers
end ConjectureLab.Collatz
