module

public import ConjectureLab.CollatzMinimumTail
public import ConjectureLab.CollatzPeakTerminals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The cost of the first two reduced residue classes modulo six

For odd targets prime to three the coefficient of the
harmonic logarithm is at most one third.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem residue_sum (r : ℕ) (a : ∀ y ∈ S, y%6 = r) (h : ∀ y ∈ S, y ≤ N) :
    ∑ y ∈ S, 1/(y:ℝ) ≤ 1 + (1/6)*(1+log N) := by
  let P := fun y : ℕ => y < 6
  have l : ∑ y ∈ S.filter P, 1/(y:ℝ) ≤ 1 := by
    have t : S.filter P ⊆ {r} := by
      intro y m
      obtain ⟨w,z⟩ := mem_filter.mp m
      exact mem_singleton.mpr ((Nat.mod_eq_of_lt z).symm.trans (a y w))
    apply (sum_le_sum_of_subset_of_nonneg t (f := fun y : ℕ => 1/(y:ℝ)) (by intros; positivity)).trans
    rw [sum_singleton]
    rcases Nat.eq_zero_or_pos r with rfl|p
    · norm_num
    exact div_le_self (by norm_num) (by exact_mod_cast p)
  let U := S.filter (fun y => ¬P y)
  have c : ∑ y ∈ U, 1/(y:ℝ) ≤ ∑ j ∈ Icc 1 N, (1/6)*(1/(j:ℝ)) := by
    apply sum_le_sum_of_injOn (fun y => y/6)
    · intro x u y v e
      have j := (a x (mem_filter.mp u).1).trans (a y (mem_filter.mp v).1).symm
      change x/6 = y/6 at e
      omega
    · intro i m
      obtain ⟨y,w,rfl⟩ := mem_image.mp m
      obtain ⟨b,g⟩ := mem_filter.mp w
      have := h y b
      unfold P at g
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro y w
      have g : ¬ y < 6 := (mem_filter.mp w).2
      have p : 0 < ((y/6:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < y/6)
      rw [div_mul_div_comm,one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 6*(y/6) ≤ y))
    · intros; positivity
  rw [← mul_sum] at c
  rw [← sum_filter_add_sum_filter_not S P]
  exact add_le_add l (c.trans (mul_le_mul_of_nonneg_left (Peaks.reciprocal_sum N) (by norm_num)))

theorem unit_sum (a : S ⊆ seen D) (h : ∀ y ∈ S, y ≤ N) :
    3 * (∑ y ∈ S, 1/(y:ℝ)) ≤ 7+log N := by
  let P := fun y : ℕ => y%6 = 1
  have l := residue_sum 1 (S := S.filter P)
    (fun _ m => (mem_filter.mp m).2) (fun y m => h y (mem_filter.mp m).1)
  have u (y) (m : y ∈ S.filter (fun y => ¬P y)) : y%6 = 5 := by
    obtain ⟨w,g⟩ := mem_filter.mp m
    obtain ⟨i,_,rfl⟩ := mem_seen.mp (a w)
    have := target_odd i
    have := target_unit i
    unfold P at g
    omega
  have t := residue_sum 5 u (fun y m => h y (mem_filter.mp m).1)
  rw [← sum_filter_add_sum_filter_not S P]
  linarith only [l,t]

theorem distinct_cost (h : normalized D < 32^(k+1)) :
    3 * (∑ y ∈ seen D, 1/(y:ℝ)) ≤ 7+k*log 31 + 3*(∑' j, bill j) := by
  let P := fun y : ℕ => y < 31^k
  have l := unit_sum (N := 31^k) (filter_subset P (seen D))
    (fun _ m => Nat.le_of_lt (mem_filter.mp m).2)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at l
  have u := tail h (filter_subset (fun y => ¬P y) (seen D))
    (fun _ m => le_of_not_gt (mem_filter.mp m).2)
  rw [← sum_filter_add_sum_filter_not (seen D) P]
  linarith only [l,u]

end
end Minima
end ConjectureLab.Collatz
