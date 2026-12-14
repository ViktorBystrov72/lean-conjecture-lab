module

public import ConjectureLab.CollatzSeparationScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The cost of the closing deletions

The exact halving just before the minimum controls the first rise.
The coordinate has one peak at the end of the true segment. This
gives a uniform ceiling on the distortion of either arc of the lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u x y k l i j : ℕ}

theorem allowance (a : Return p u x k l y) (h : 3^u < 2^p) :
    3*x+1 ≤ ratio p u * (3*(x:ℝ)) := by
  obtain ⟨m,t,b⟩ := a.bottom
  have low := (b.band a h).2.1
  have sum : Markers.gap p u + 3^u = 2^p := Nat.sub_add_cancel h.le
  have le : 2*(m+1) ≤ 3*x+1 := by have := b.initial; have := a.odd; omega
  have up : 3^u*(3*x+1) ≤ 2^p*(3*x) := by
    nlinarith only [Nat.mul_le_mul_left (Markers.gap p u) le,low,sum,
      congrArg (fun t => t*(3*x)) sum]
  simpa using le_ratio up

theorem peak (a : Return p u x k l y) (h : 3^u < 2^p) :
    coord (track x k) k ≤ ratio p u ^2 * x := by
  rw [coord,track_first _ _ le_rfl,track_weight,min_self,a.segment.1,a.segment.2]
  have b : 2^k*(3*y) ≤ 2^p*(3*x+1) := by
    rw [← a.length,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := a.high; omega)
  have lo : (2:ℝ)^k*(3*y) ≤ 2^p*(3*(x:ℝ)+1) := by exact_mod_cast b
  have c : ratio k u * (3*(y:ℝ)) ≤ ratio p u * (3*(x:ℝ)+1) := by
    unfold ratio
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right lo (by positivity)
  have t := c.trans (mul_le_mul_of_nonneg_left (allowance a h) (ratio_pos _ _).le)
  nlinarith only [t]

theorem endpoints (a : Return p u x k l y) :
    coord (track x k) 0 = x ∧ coord (track x k) p = ratio p u * x := by
  rw [coord_zero,coord,a.lap.loop,a.lap.total,track_first _ _ (Nat.zero_le _)]
  exact ⟨rfl,rfl⟩

theorem within (a : Return p u x k l y) (h : 3^u < 2^p) (hi : i ≤ p) :
    (x:ℝ) ≤ coord (track x k) i ∧ coord (track x k) i ≤ ratio p u ^2 * x := by
  rcases le_or_gt i k with le | gt
  · exact ⟨(endpoints a).1.symm.le.trans (coord_true x (Nat.zero_le i) le),
      (coord_true x le le_rfl).trans (peak a h)⟩
  · refine ⟨?_,(coord_drop x le_rfl gt.le).trans (peak a h)⟩
    calc
      (x:ℝ) ≤ ratio p u * x := le_mul_of_one_le_left (by positivity) (ratio_large h).le
      _ = coord (track x k) p := (endpoints a).2.symm
      _ ≤ _ := coord_drop x gt.le hi

theorem across (a : Return p u x k l y) (h : 3^u < 2^p) (lo : i ≤ j) (hi : j ≤ p) :
    coord (track x k) j ≤ ratio p u ^2 * coord (track x k) i ∧
    coord (track x k) i ≤ ratio p u * coord (track x k) j := by
  have r := ratio_large h
  have t := within a h (lo.trans hi)
  have s := within a h hi
  refine ⟨s.2.trans (mul_le_mul_of_nonneg_left t.1 (sq_nonneg _)),?_⟩
  rcases le_or_gt j k with le | gt
  · exact (coord_true x lo le).trans (le_mul_of_one_le_left ((Nat.cast_nonneg x).trans s.1) r.le)
  · have b := (endpoints a).2.symm.le.trans (coord_drop x gt.le hi)
    rw [pow_two,mul_assoc] at t
    exact t.2.trans (mul_le_mul_of_nonneg_left b (ratio_pos _ _).le)

end
end Separation
end ConjectureLab.Collatz
