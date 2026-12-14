module

public import ConjectureLab.CollatzResidueOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite telescoping bound for the mean charge
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem pair_sum (F : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ range (2*n), F x = ∑ z ∈ range n, (F (2*z) + F (2*z+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

theorem permute_odd (F : ℝ → ℝ) (k : ℕ) :
    ∑ z ∈ range (2^k), F (offset k (3*z+2)) =
      ∑ z ∈ range (2^k), F (offset k z) := by
  let P := fun z : ℕ => (3*z+2)%2^k
  let S := range (2^k)
  have inj : Set.InjOn P S := by
    intro i hi j hj e
    have h : 3*i+2 ≡ 3*j+2 [MOD 2^k] := e
    have cop := (by decide : Nat.Coprime 2 3).pow_left k
    exact (Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 2) h)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have surj : S.image P = S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_image_of_injOn inj]
  calc
    _ = ∑ z ∈ S.image P, F (offset k z) := by
      rw [sum_image inj]
      simp only [P,S,offset_mod]
    _ = _ := by rw [surj]

def mean (k : ℕ) (F : ℝ → ℝ) :=
  (∑ x ∈ range (2^k), F (offset k x)) / (2:ℝ)^k

def amount (k : ℕ) :=
  (∑ x ∈ range (2^(k+1)), fee k x) / (2:ℝ)^(k+1)

def averageStep (F : ℝ → ℝ) (r : ℝ) := (F (2*r)+F (back r))/2

theorem mean_step (k : ℕ) (F : ℝ → ℝ) :
    mean (k+1) F = mean k (averageStep F) := by
  unfold mean averageStep
  rw [pow_succ' (2:ℕ),pair_sum]
  simp only [even_offset,odd_offset]
  rw [sum_add_distrib,permute_odd (fun r => F (back r)),← sum_div,sum_add_distrib,
    pow_succ (2:ℝ)]
  ring

theorem amount_eq (k : ℕ) : amount k = mean k charge / 2 := by
  unfold amount mean
  rw [pow_succ' (2:ℕ),pair_sum]
  simp only [even_fee,odd_fee,zero_add]
  rw [permute_odd,pow_succ (2:ℝ)]
  ring

theorem amount_nonneg (k : ℕ) : 0 ≤ amount k :=
  div_nonneg (sum_nonneg fun x _ => fee_nonneg k x) (by positivity)

theorem mean_nonneg (k : ℕ) : 0 ≤ mean k potential := by
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro i _
  exact div_nonneg (by norm_num) (by linarith only [offset_floor k i])

theorem mean_pays (k : ℕ) : mean (k+1) potential + amount k ≤ mean k potential := by
  rw [mean_step,amount_eq]
  unfold mean
  rw [div_right_comm,← add_div, sum_div _ _ 2,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  unfold averageStep
  linarith only [two_branch (offset_floor k i)]

theorem amount_tail (m n : ℕ) :
    ∑ i ∈ range n, amount (m+i) ≤ mean m potential := by
  induction n generalizing m with
  | zero => simpa using mean_nonneg m
  | succ n ih =>
    rw [sum_range_succ',Nat.add_zero]
    apply le_trans _ (mean_pays m)
    apply add_le_add_left
    simpa only [← Nat.add_assoc, Nat.add_right_comm m 1] using ih (m+1)

end
end ResidueBounds
end ConjectureLab.Collatz
