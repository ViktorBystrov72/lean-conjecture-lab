module

public import ConjectureLab.CollatzReturnFrequency
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spacing from the two-logarithm estimates

For m and j up to n, a distance |m angle - j| is a two-logarithm
form divided by the log width. The power bound holds for all n,
with a sharper bound through the finite certificate range.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def Spaced (n : ℕ) (ρ : ℝ) : Prop :=
  1 < (46*(n:ℝ))^15*ρ ∧ (n ≤ 2^2043 → 1 < (46*(n:ℝ))^3*ρ^2)

variable {m j n : ℕ}

theorem width_small : 16*width < 1 := by
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < radix by exact_mod_cast radix_pos)
  have r : 16*((radix:ℝ)-1) < 1 := by norm_num [radix]
  unfold width
  linarith

theorem angle_form (m j : ℕ) :
    |LogTwoThree.diff (19*m+27*j) (12*m+17*j)| = width*|(m:ℝ)*angle-j| := by
  have e : LogTwoThree.diff (19*m+27*j) (12*m+17*j) = -(width*((m:ℝ)*angle-j)) := by
    unfold LogTwoThree.diff angle
    rw [mul_sub,mul_left_comm, mul_div_cancel₀ _ width_pos.ne']
    unfold width radix stride
    push_cast
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat]
    ring
  rw [e,abs_neg,abs_mul,abs_of_pos width_pos]

theorem spaced_form (p : 0 < m) (a : m ≤ n) (b : j ≤ n) :
    Spaced n |(m:ℝ)*angle-j| := by
  let k := 19*m+27*j
  have kp : 0 < k := by omega
  have l : (k:ℝ) ≤ 46*n := by exact_mod_cast (show k ≤ 46*n by omega)
  have pos : 0 < |(m:ℝ)*angle-j| := abs_pos.mpr (sub_ne_zero.mpr (angle_ne p j))
  have w := width_pos
  constructor
  · have hi := LogTwoThree.uniform_bound kp (12*m+17*j)
    unfold k at hi
    rw [angle_form] at hi
    calc
      _ ≤ 16*(k:ℝ)^15*(width*|(m:ℝ)*angle-j|) := hi
      _ = 16*width*((k:ℝ)^15*|(m:ℝ)*angle-j|) := by ring
      _ < (k:ℝ)^15*|(m:ℝ)*angle-j| := mul_lt_of_lt_one_left (by positivity) width_small
      _ ≤ _ := by gcongr
  · intro t
    have r : k < 2^2049 := by omega
    have hi := LogTwoThree.finite_bound kp r (12*m+17*j)
    unfold k at hi
    rw [angle_form] at hi
    have sq : (16*width)^2 < 1 := by
      nlinarith only [width_small,mul_pos (by norm_num : (0:ℝ)<16) w]
    calc
      _ ≤ 256*(k:ℝ)^3*(width*|(m:ℝ)*angle-j|)^2 := hi
      _ = (16*width)^2*((k:ℝ)^3*|(m:ℝ)*angle-j|^2) := by ring
      _ < (k:ℝ)^3*|(m:ℝ)*angle-j|^2 := mul_lt_of_lt_one_left (by positivity) sq
      _ ≤ _ := by gcongr


end
end ReturnRotation
end ConjectureLab.Collatz
