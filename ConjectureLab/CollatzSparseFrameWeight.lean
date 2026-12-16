module

public import ConjectureLab.CollatzSparseFrameCriterion
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Minimum basis weights and their values on block-sum kernels

There are only finitely many choices of a retained coordinate
basis at each place. The usual sum of the three independent minima
is the minimum over triples. For a block-sum kernel, this minimum
is exactly the negative of the partition excess.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Module

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d n : ℕ}
  {W : Submodule ℚ (ι → ℚ)} {L : Layout ι}

theorem Grouping.transversal (P : Grouping ι d) (s : Fin (d+1) → ι)
    (a : Function.RightInverse s P.idx) : CoordinateBasis P.space (univ.image s)ᶜ := by
  apply basis_of_unique
  · rw [card_compl,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin,← P.dimension]
    omega
  intro u hu van
  funext i
  let j := s (P.idx i)
  have eq : P.idx j=P.idx i := a _
  have zj : u j=0 := van j (notMem_compl.mpr (mem_image_of_mem s (mem_univ _)))
  let y := fun r : ι => (if r=i then (1:ℚ) else 0) - (if r=j then (1:ℚ) else 0)
  have hy : y ∈ P.space := by
    apply P.space_iff.mpr
    intro k
    simp only [y,sum_sub_distrib,sum_ite_eq',Grouping.mem,eq,sub_self]
  have h := relations_iff.mp hu y hy
  change u i=0
  simpa only [y,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq',
    mem_univ,ite_true,zj,sub_zero] using h

def scores (L : Layout ι) (W : Submodule ℚ (ι → ℚ)) : Set ℝ :=
  {a | ∃ I : Fin 3 → Finset ι, (∀ v, BasisAt W (L v) (I v)) ∧
    (∑ v, ∑ i ∈ I v, (L v).w i) = a}

def weight (L : Layout ι) (W : Submodule ℚ (ι → ℚ)) : ℝ := sInf (scores L W)

omit [DecidableEq ι] in
theorem finite_scores (L : Layout ι) (W : Submodule ℚ (ι → ℚ)) : (scores L W).Finite := by
  apply (Set.finite_range (fun I : Fin 3 → Finset ι => ∑ v, ∑ i ∈ I v, (L v).w i)).subset
  rintro a ⟨I,_,e⟩
  exact ⟨I,e⟩

theorem Balanced.least [Nonempty ι] (b : Balanced W) (L : Layout ι) :
    IsLeast (scores L W) (weight L W) := by
  obtain ⟨k,_,P,I,h,e⟩ := b.achieves L
  have ne : (scores L W).Nonempty := ⟨_,I,h,e⟩
  exact ne.isLeast_csInf (finite_scores L W)

theorem Grouping.weight_eq (P : Grouping ι d) (L : Layout ι) :
    weight L P.space = -gap L P := by
  apply IsLeast.csInf_eq
  constructor
  · choose I a b using fun v => (L v).realize P P.transversal
    exact ⟨I,a,by simp only [b,gap,sum_neg_distrib]⟩
  rintro a ⟨I,b,rfl⟩
  rw [gap,← sum_neg_distrib]
  exact sum_le_sum fun v _ => Grouping.basis_bound (b v).1 (L v)

theorem weight_le_partition [Nonempty ι] (b : Balanced W) (L : Layout ι) :
    ∃ k : ℕ, finrank ℚ W + (k+1) = Fintype.card ι ∧
      ∃ P : Grouping ι k, weight L W ≤ weight L P.space := by
  obtain ⟨k,h,P,I,basis,e⟩ := b.achieves L
  refine ⟨k,h,P,?_⟩
  rw [P.weight_eq]
  exact (b.least L).2 ⟨I,basis,e⟩

theorem weight_criterion [Nonempty ι] :
    Semistable L ↔ ∀ W : Submodule ℚ (ι → ℚ), Balanced W → weight L W ≤ 0 := by
  constructor
  · intro ss W b
    obtain ⟨I,a,h⟩ := ss W b
    exact ((b.least L).2 ⟨I,a,rfl⟩).trans h
  intro h W b
  obtain ⟨I,a,e⟩ := (b.least L).1
  exact ⟨I,a,e.trans_le (h W b)⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
