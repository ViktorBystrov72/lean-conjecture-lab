module

public import ConjectureLab.CollatzMinimumCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for the large targets

If the final normalized minimum is below 32^(k+1), the cost of
all distinct targets at least 31^k is bounded independently of k
and the number of depths.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def bill (j : ℕ) : ℝ := 65*(5*(j:ℝ)+1)*(243/248:ℝ)^j

theorem bill_nonneg (j : ℕ) : 0 ≤ bill j := by unfold bill; positivity

theorem bill_sum : Summable bill := by
  have l : ‖(243/248:ℝ)‖ < 1 := by norm_num
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 l
  have b := summable_geometric_of_norm_lt_one l
  refine ((a.mul_left 325).add (b.mul_left 65)).congr ?_
  intro j
  simp only [bill,pow_one]
  ring

theorem block_bill (h : normalized D < 32^(j+1)) (a : S ⊆ seen D)
    (l : ∀ y ∈ S, 31^j ≤ y) (u : ∀ y ∈ S, y < 31^(j+1)) :
    ∑ y ∈ S, 1/(y:ℝ) ≤ bill j := by
  have f := seen_count h a (fun y m => (u y m).trans_le
    (Nat.pow_le_pow_left (by decide : 31 ≤ 32) _))
  have g : (8:ℝ)^j * S.card ≤ 65*243^j*(5*j+1) := by exact_mod_cast f
  calc
    _ ≤ ∑ _y ∈ S, 1/(31:ℝ)^j := sum_le_sum fun y m =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast l y m)
    _ = (S.card:ℝ)/31^j := by simp [div_eq_mul_inv]
    _ ≤ bill j := by
      rw [bill,div_pow,show (248:ℝ) = 8*31 by norm_num,mul_pow]
      field_simp
      linarith only [g]

theorem tail_finite (h : normalized D < 32^(k+1)) (a : S ⊆ seen D)
    (l : ∀ y ∈ S, 31^k ≤ y) (u : ∀ y ∈ S, y < 31^(k+r)) :
    ∑ y ∈ S, 1/(y:ℝ) ≤ ∑ j ∈ range r, bill (k+j) := by
  induction r generalizing k S with
  | zero =>
    have e : S = ∅ := eq_empty_of_forall_notMem fun y m => (u y m).not_ge (l y m)
    simp [e]
  | succ r ih =>
    let P := fun y : ℕ => y < 31^(k+1)
    have t := block_bill h ((filter_subset P S).trans a)
      (fun y m => l _ (mem_filter.mp m).1) (fun y m => (mem_filter.mp m).2)
    have w : normalized D < 32^(k+1+1) := h.trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
    have v := ih w ((filter_subset (fun y => ¬P y) S).trans a)
      (fun _ m => le_of_not_gt (mem_filter.mp m).2) (fun y m => by
        rw [show k+1+r = k+(r+1) by omega]
        exact u y (mem_filter.mp m).1)
    rw [← sum_filter_add_sum_filter_not S P, sum_range_succ']
    simpa only [Nat.add_zero,add_comm,add_left_comm,add_assoc] using add_le_add t v

theorem tail (h : normalized D < 32^(k+1)) (a : S ⊆ seen D)
    (l : ∀ y ∈ S, 31^k ≤ y) : ∑ y ∈ S, 1/(y:ℝ) ≤ ∑' j, bill j := by
  let r := S.sup id
  have e (y) (m : y ∈ S) : y < 31^(k+r) := by
    have w : y ≤ r := le_sup (f := id) m
    exact (w.trans (Nat.le_add_left r k)).trans_lt (Nat.lt_pow_self (by decide))
  refine (tail_finite h a l e).trans ?_
  rw [← sum_image (show Set.InjOn (fun j => k+j) ↑(range r)
    from fun _ _ _ _ b => Nat.add_left_cancel b)]
  exact bill_sum.sum_le_tsum _ (fun _ _ => bill_nonneg _)

end
end Minima
end ConjectureLab.Collatz
