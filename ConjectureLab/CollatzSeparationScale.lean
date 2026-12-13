module

public import ConjectureLab.CollatzSeparationSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Endpoint coordinates along a mixed lap

The coordinate at a vertex uses its lower endpoint and removes the
leading multiplier of the path so far. It increases weakly on shortcut
steps and decreases weakly on the closing deletions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X : ℕ → ℕ} {p u x y k l i j q d : ℕ}

def ratio (q d : ℕ) : ℝ := 2^q / 3^d

theorem ratio_pos (q d : ℕ) : 0 < ratio q d := by
  unfold ratio; positivity

theorem ratio_add (i j a b : ℕ) :
    ratio (i+j) (a+b) = ratio i a * ratio j b := by
  unfold ratio
  rw [pow_add,pow_add,div_mul_div_comm]

theorem ratio_large (h : 3^u < 2^p) : 1 < ratio p u := by
  unfold ratio
  rw [one_lt_div (by positivity)]
  exact_mod_cast h

theorem ratio_le (h : 2^q*y ≤ 3^d*x) : ratio q d * y ≤ x := by
  unfold ratio
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (x:ℝ)]
  exact_mod_cast h

theorem le_ratio (h : 3^d*x ≤ 2^q*y) : (x:ℝ) ≤ ratio q d * y := by
  unfold ratio
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (x:ℝ)]
  exact_mod_cast h

def coord (X : ℕ → ℕ) (i : ℕ) : ℝ := ratio i (weight X i) * X i

theorem coord_zero (X : ℕ → ℕ) : coord X 0 = X 0 := by
  simp [coord,weight,ratio]

theorem coord_link (len : i+q=j) (num : weight X i+d=weight X j) :
    coord X j = ratio i (weight X i) * (ratio q d * X j) := by
  unfold coord
  rw [← num]
  conv => lhs; arg 1; arg 1; rw [← len]
  rw [ratio_add,mul_assoc]

theorem coord_true (x : ℕ) (lo : i ≤ j) (hi : j ≤ k) :
    coord (track x k) i ≤ coord (track x k) j := by
  have e := oddSteps_add i (j-i) x
  have a := (Markers.transfer (orbit shortcut i x) (j-i)).lower
  rw [← shortcut_orbit_add,Nat.add_sub_of_le lo] at a
  rw [Nat.add_sub_of_le lo] at e
  have num : weight (track x k) i+oddSteps (j-i) (orbit shortcut i x) = weight (track x k) j := by
    rw [track_weight,track_weight,min_eq_left (lo.trans hi),min_eq_left hi,e]
  rw [coord_link (Nat.add_sub_of_le lo) num]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos _ _).le
  rw [track_first _ _ (lo.trans hi),track_first _ _ hi]
  exact le_ratio a

theorem coord_drop (x : ℕ) (lo : k ≤ i) (hi : i ≤ j) :
    coord (track x k) j ≤ coord (track x k) i := by
  have num : weight (track x k) i+0 = weight (track x k) j := by
    rw [track_weight,track_weight,min_eq_right lo,min_eq_right (lo.trans hi),Nat.add_zero]
  rw [coord_link (Nat.add_sub_of_le hi) num]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos _ _).le
  apply ratio_le
  have eq : track x k j = track x k i/2^(j-i) := by
    unfold track
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.div_div_eq_div_mul,← pow_add,
      show i-k+(j-i)=j-k by omega]
  rw [eq,pow_zero,one_mul]
  exact Nat.mul_div_le _ _

end
end Separation
end ConjectureLab.Collatz
