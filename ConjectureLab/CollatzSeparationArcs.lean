module

public import ConjectureLab.CollatzSeparationPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Distortion of both directed arcs

The product of the multipliers of two complementary arcs is the
full-lap multiplier. A two-sided bound on the coordinates therefore
works also on the arc that passes through position zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X : ℕ → ℕ} {p u x y k l i j q t d e : ℕ}

theorem directed (len : i+q=j) (num : weight X i+d=weight X j) (time : q+t=p) (count : d+e=u)
    (forward : coord X j ≤ ratio p u ^2 * coord X i)
    (reverse : coord X i ≤ ratio p u * coord X j) :
    ratio q d * X j ≤ ratio p u ^2 * X i ∧ ratio t e * X i ≤ ratio p u ^2 * X j := by
  rw [coord_link len num,coord,mul_left_comm (ratio p u ^2)] at forward
  rw [coord_link len num,coord,mul_left_comm (ratio p u)] at reverse
  refine ⟨le_of_mul_le_mul_left forward (ratio_pos _ _),?_⟩
  have b := le_of_mul_le_mul_left reverse (ratio_pos _ _)
  have prod : ratio q d * ratio t e = ratio p u := by rw [← ratio_add,time,count]
  apply le_of_mul_le_mul_left _ (ratio_pos q d)
  rw [← mul_assoc,prod,mul_left_comm (ratio q d),pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left b (ratio_pos _ _).le

theorem arcs (a : Return p u x k l y) (h : 3^u < 2^p) (lo : i < j) (hi : j < p) :
    ∃ q t d e, 0 < q ∧ q < p ∧ 0 < t ∧ t < p ∧
      Passage (fun _ => True) (track x k i) q d 0 (track x k j) ∧
      Passage (fun _ => True) (track x k j) t e 0 (track x k i) ∧
      ratio q d * track x k j ≤ ratio p u ^2 * track x k i ∧
      ratio t e * track x k i ≤ ratio p u ^2 * track x k j := by
  obtain ⟨q,t,d,e,pos,short,len,num,time,count,left,right⟩ := a.lap.split lo hi
  have f := across a h lo.le hi.le
  exact ⟨q,t,d,e,pos,short,by omega,by omega,left,right,directed len num time count f.1 f.2⟩

theorem Sharp.smaller (s : Sharp p u) (short : q < p) {v : ℕ} (low : 3^v < 2^q) :
    ratio p u ^2 < ratio q v := by
  rw [pow_two,← ratio_add]
  unfold ratio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast s.margin q short v low

theorem expand {a : ℕ} (le : 3^a*x ≤ y)
    (up : 3^d ≤ 2^q*3^a) (pos : 0 < q) :
    ∃ v, 3^v < 2^q ∧ ratio q v * x ≤ ratio q d * y := by
  let v := d-a
  have eq : v+a = max d a := by unfold v; omega
  have lo : 3^v < 2^q := by
    apply lt_of_le_of_ne _ (powers_ne pos _)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^a by positivity)
    rw [← pow_add,eq]
    rcases le_total a d with h|h
    · rwa [max_eq_left h]
    · rw [max_eq_right h]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)
  refine ⟨v,lo,?_⟩
  have wide : 3^d*x ≤ 3^v*y := by
    calc
      _ ≤ 3^(v+a)*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 3^v*(3^a*x) := by rw [pow_add,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ le
  have wide' : (3:ℝ)^d*x ≤ 3^v*y := by exact_mod_cast wide
  unfold ratio
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left wide' (by positivity : (0:ℝ) ≤ 2^q)]

end
end Separation
end ConjectureLab.Collatz
