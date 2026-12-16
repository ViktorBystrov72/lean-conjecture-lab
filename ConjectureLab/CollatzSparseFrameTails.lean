module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Comparing two pairs of finite sums by their upper tails

Clipping the highest level to the next one keeps every tail
comparison below that level and removes exactly the top jump.
There is no assumption that the original weights are distinct.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset

noncomputable section

variable {ι : Type} {A B C D : Finset ι} {s : Finset ℝ} {f : ι → ℝ} {t a : ℝ}

def above (f : ι → ℝ) (I : Finset ι) (t : ℝ) := (I.filter fun i => t < f i).card

theorem clip_sum (f : ι → ℝ) (I : Finset ι) (gap : ∀ i, t < f i → f i=a) :
    ∑ i ∈ I, f i = (∑ i ∈ I, min (f i) t) + (above f I t:ℝ) * (a-t) := by
  calc
    _ = ∑ i ∈ I, (min (f i) t + if t < f i then a-t else 0) := by
      apply sum_congr rfl
      intro i _
      split
      next h => rw [min_eq_right h.le,gap i h,add_sub_cancel]
      next h => rw [min_eq_left (le_of_not_gt h),add_zero]
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
      rfl

theorem clip_above (f : ι → ℝ) (I : Finset ι) (x t : ℝ) :
    above (fun i => min (f i) t) I x = if x<t then above f I x else 0 := by
  rcases lt_or_ge x t with lt|le
  · simp [above,lt_min_iff,lt]
  simp [above,lt_min_iff,le.not_gt]

theorem tails_dominate (sz : A.card + B.card = C.card + D.card)
    (ne : s.Nonempty) (cover : ∀ i, f i ∈ s)
    (tails : ∀ t, above f A t + above f B t ≤ above f C t + above f D t) :
    (∑ i ∈ A, f i) + (∑ i ∈ B, f i) ≤ (∑ i ∈ C, f i) + (∑ i ∈ D, f i) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    let a := s.max' ne
    have ha : a∈s := max'_mem _ _
    by_cases next : (s.erase a).Nonempty
    swap
    · have const (i : ι) : f i=a :=
        by_contra fun h => next ⟨_,mem_erase.mpr ⟨h,cover i⟩⟩
      simp only [const,sum_const,nsmul_eq_mul,← add_mul,← Nat.cast_add,sz]
      exact le_rfl
    let t := (s.erase a).max' next
    have ht : t ∈ s.erase a := max'_mem _ _
    have bound : t ≤ a := le_max' _ _ (mem_erase.mp ht).2
    have gap (i : ι) (h : t < f i) : f i=a := by
      by_contra z
      exact h.not_ge (le_max' _ _ (mem_erase.mpr ⟨z,cover i⟩))
    have newcover (i : ι) : min (f i) t ∈ s.erase a := by
      by_cases e : f i=a
      · rwa [e,min_eq_right bound]
      have h := mem_erase.mpr ⟨e,cover i⟩
      exact (min_eq_left (show f i ≤ t from le_max' _ _ h)).symm ▸ h
    have clipped := ih _ (erase_ssubset ha) next newcover (by
      intro x
      simp only [clip_above]
      split
      · exact tails _
      exact le_rfl)
    have h : (above f A t:ℝ)+above f B t ≤ (above f C t:ℝ)+above f D t := by
      exact_mod_cast tails t
    rw [clip_sum f A gap,clip_sum f B gap,clip_sum f C gap,clip_sum f D gap]
    linarith only [clipped,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr bound)]

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
