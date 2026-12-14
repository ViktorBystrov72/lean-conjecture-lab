module

public import ConjectureLab.CollatzMinimumWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Converting exponential growth to many visits to a small target

In the converse direction it is enough to allow targets in a
fixed finite interval. The cutoff depends only on the rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def low (L N D : ℕ) := (Ico N D).filter fun i => target i < L

theorem low_count (L N D : ℕ) :
    (low L N D).card = ∑ y ∈ range L, (visits N D y).card := by
  have h (i) (u : i ∈ low L N D) : target i ∈ range L :=
    mem_range.mpr (mem_filter.mp u).2
  have e (y) (m : y ∈ range L) :
      (low L N D).filter (fun i => target i = y) = visits N D y := by
    ext i
    simp only [low,visits,mem_filter]
    have := mem_range.mp m
    grind
  rw [card_eq_sum_ones (low L N D),← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl fun y m => by rw [e y m]; simp

theorem low_charge (p : 0 < L) (l : N ≤ D) :
    3 * gainOn N D ≤ (low L N D).card + ((D-N:ℕ):ℝ)/L := by
  apply (gain_upper l).trans
  let S := Ico N D
  let P := fun i => target i < L
  have a : ∑ i ∈ S.filter P, 1/(target i:ℝ) ≤ ((low L N D).card:ℝ) := by
    apply (sum_le_sum (g := fun _ => (1:ℝ))
      (fun i _ => div_le_self (by norm_num) (by exact_mod_cast target_pos i))).trans
    simp only [low,S,P,sum_const,nsmul_eq_mul,mul_one,le_refl]
  have b : ∑ i ∈ S.filter (fun i => ¬ P i), 1/(target i:ℝ) ≤ ((D-N:ℕ):ℝ)/L := by
    calc
      _ ≤ ∑ _i ∈ S.filter (fun i => ¬ P i), 1/(L:ℝ) := by
        refine sum_le_sum fun i h => one_div_le_one_div_of_le (by positivity) ?_
        exact Nat.cast_le.mpr (le_of_not_gt (mem_filter.mp h).2)
      _ ≤ ∑ _i ∈ S, 1/(L:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := by simp [S,div_eq_mul_inv]
  rw [← sum_filter_add_sum_filter_not (Ico N D) P]
  exact add_le_add a b

theorem gain_many (p : 0 < L) (l : N ≤ D) (e : ((D-N:ℕ):ℝ) ≤ L * gainOn N D) :
    ∃ y < L, D-N ≤ L^2 * (visits N D y).card := by
  by_contra! h
  have u := sum_lt_sum_of_nonempty (show (range L).Nonempty from ⟨0,mem_range.mpr p⟩) (fun y m => h y (mem_range.mp m))
  rw [← mul_sum,← low_count,sum_const,card_range,smul_eq_mul,pow_two,mul_assoc] at u
  have v : (L:ℝ)*(low L N D).card < ((D-N:ℕ):ℝ) := by
    exact_mod_cast Nat.lt_of_mul_lt_mul_left u
  have b := mul_le_mul_of_nonneg_left (low_charge p l) (Nat.cast_nonneg L)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at b
  linarith only [e,b,v,Nat.cast_nonneg (α := ℝ) (D-N)]

theorem cutoff (h : 0 < c) :
    ∃ L : ℕ, 0 < L ∧ ∀ {N D : ℕ}, N ≤ D → c * (D-N:ℕ) ≤ gainOn N D →
      ∃ y < L, D-N ≤ L^2 * (visits N D y).card := by
  obtain ⟨L,q⟩ := exists_nat_gt (1/c)
  have p : 0 < L := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 1/c) q)
  rw [div_lt_iff₀ h] at q
  refine ⟨L,p,fun {N D} l e => gain_many p l ?_⟩
  have a := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg L)
  linarith only [a,mul_le_mul_of_nonneg_right q.le (Nat.cast_nonneg (α := ℝ) (D-N))]

end
end Minima
end ConjectureLab.Collatz
