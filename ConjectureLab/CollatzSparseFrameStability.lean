module

public import ConjectureLab.CollatzSparseFrameDual
public import ConjectureLab.CollatzSparseFramePartition
import Mathlib.Tactic.Linarith

/-!
# A semistable quotient by finite optimization

Each place can omit a different transversal of the same partition.
For the partition built from the relation space, every transversal
leaves a basis. Taking a highest-weight representative in every
class converts the total basis weight to the negative of the
partition excess.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Module

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {d k n : ℕ} {W : Submodule ℚ (ι → ℚ)} {L : Layout ι}

def BasisAt (W : Submodule ℚ (ι → ℚ)) (F : Frame ι) (I : Finset ι) : Prop :=
  CoordinateBasis W I ∧ F.skip ∉ I

def Semistable (L : Layout ι) : Prop :=
  ∀ W : Submodule ℚ (ι → ℚ), Balanced W →
    ∃ I : Fin 3 → Finset ι, (∀ v, BasisAt W (L v) (I v)) ∧
      (∑ v, ∑ i ∈ I v, (L v).w i) ≤ 0

theorem Frame.realize (F : Frame ι) (P : Grouping ι d)
    (good : ∀ s : Fin (d+1) → ι, Function.RightInverse s P.idx →
      CoordinateBasis W (univ.image s)ᶜ) :
    ∃ I : Finset ι, BasisAt W F I ∧ (∑ i ∈ I, F.w i) = -F.excess P := by
  obtain ⟨s,a,b,c⟩ := F.representatives P
  refine ⟨_,⟨good s a,notMem_compl.mpr (mem_image.mpr ⟨_,mem_univ _,b⟩)⟩,?_⟩
  have h := sum_compl_add_sum (univ.image s) F.w
  rw [sum_image a.injective.injOn,F.total] at h
  simp only [Frame.excess,c]
  linarith only [h]

theorem Balanced.achieves [Nonempty ι] (h : Balanced W) (L : Layout ι) :
    ∃ k : ℕ, finrank ℚ W + (k+1) = Fintype.card ι ∧
      ∃ (P : Grouping ι k) (I : Fin 3 → Finset ι),
        (∀ v, BasisAt W (L v) (I v)) ∧ (∑ v, ∑ i ∈ I v, (L v).w i) = -gap L P := by
  obtain ⟨k,dim,f,onto,good⟩ := partition h
  let P : Grouping ι k := ⟨f,onto⟩
  choose I a b using fun v => (L v).realize P good
  exact ⟨k,dim,P,I,a,by simp only [b,gap,sum_neg_distrib]⟩

theorem Admits.semistable [Nonempty ι] (ad : Admits L) : Semistable L := by
  intro W h
  obtain ⟨k,_,P,I,b,e⟩ := h.achieves L
  exact ⟨I,b,e.trans_le (neg_nonpos.mpr (ad k P))⟩

theorem quotient (L : Layout (Fin (n+1))) (hn : 0 < n) (norm : Normalized L) :
    ∃ d : ℕ, ∃ hd : 0 < d, d ≤ n ∧ ∃ P : Grouping (Fin (n+1)) d,
      cost L P ≤ 0 ∧ Normalized (reduce L P hd) ∧ Semistable (reduce L P hd) := by
  obtain ⟨d,hd,le,P,best⟩ := minimize L hn
  exact ⟨d,hd,le,P,best.nonpos hd,norm.reduce P hd,(best.admits hd).semistable⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
