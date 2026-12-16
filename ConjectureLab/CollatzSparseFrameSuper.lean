module

public import ConjectureLab.CollatzSparseFrameGreedy
public import ConjectureLab.CollatzSparseFrameTails
public import ConjectureLab.CollatzSparseFrameSlope
import Mathlib.Tactic.Linarith

/-!
# Supermodularity of the minimum basis weight

The heavy tails of two greedy bases are majorized jointly by the
tails of arbitrary bases for the sum and the intersection. The
dimension formula supplies the equality of total cardinalities.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {ι : Type} [Fintype ι] {W V : Submodule ℚ (ι → ℚ)} {L : Layout ι}

theorem Balanced.upper (bw : Balanced W) (bv : Balanced V) : Balanced (W ⊔ V) := by
  intro x h
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  simp only [Pi.add_apply,sum_add_distrib,bw _ ha,bv _ hb,add_zero]

variable [DecidableEq ι]

theorem Frame.super (F : Frame ι) (bw : Balanced W) (bv : Balanced V)
    {C D : Finset ι} (bc : BasisAt (W ⊔ V) F C) (bd : BasisAt (W ⊓ V) F D) :
    ∃ A B, BasisAt W F A ∧ BasisAt V F B ∧
      (∑ i ∈ A, F.w i) + (∑ i ∈ B, F.w i) ≤ (∑ i ∈ C, F.w i) + (∑ i ∈ D, F.w i) := by
  obtain ⟨A,ba,ea⟩ := bw.greedy F
  obtain ⟨B,bb,eb⟩ := bv.greedy F
  refine ⟨A,B,ba,bb,tails_dominate ?_ (s:=univ.image F.w)
    ⟨_,mem_image_of_mem F.w (mem_univ F.skip)⟩ (fun i => mem_image_of_mem _ (mem_univ i)) ?_⟩
  · rw [ba.1.1,bb.1.1,bc.1.1,bd.1.1,Submodule.finrank_sup_add_finrank_inf_eq]
  intro t
  change F.tail A t + F.tail B t ≤ F.tail C t + F.tail D t
  rw [ea,eb]
  exact (kernel_super W V _).trans (Nat.add_le_add (bc.tail_ge t) (bd.tail_ge t))

theorem supermodular [Nonempty ι] (L : Layout ι) (bw : Balanced W) (bv : Balanced V) :
    weight L W + weight L V ≤ weight L (W ⊔ V) + weight L (W ⊓ V) := by
  have bi : Balanced (W ⊓ V) := bw.lower inf_le_left
  obtain ⟨C,bc,ec⟩ := ((bw.upper bv).least L).1
  obtain ⟨D,bd,ed⟩ := (bi.least L).1
  choose A B ba bb e using fun v => (L v).super bw bv (bc v) (bd v)
  have h := sum_le_sum (s:=univ) (fun v _ => e v)
  rw [sum_add_distrib,sum_add_distrib,ec,ed] at h
  exact (add_le_add ((bw.least L).2 ⟨A,ba,rfl⟩) ((bv.least L).2 ⟨B,bb,rfl⟩)).trans h

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
