module

public import ConjectureLab.CollatzSparseFrameCriterion
public import ConjectureLab.CollatzSparseHeightGrid
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer points on the sum-zero hyperplane

Adjoin the negative of the total. The absence of a vanishing
nonempty subsum becomes the absence of a vanishing nonempty proper
subsum. This property survives every surjective grouping.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset

variable {ι : Type} [Fintype ι] {n d : ℕ} {x : ι → ℤ} {z : Fin n → ℤ}

structure ProperSums (x : ι → ℤ) : Prop where
  total : (∑ i, x i) = 0
  nz : ∀ I : Finset ι, I.Nonempty → (∃ i, i∉I) → ∑ i ∈ I, x i ≠ 0

theorem ProperSums.coord [Nontrivial ι] (p : ProperSums x) (i : ι) : x i ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  simpa only [sum_singleton] using p.nz {i} (singleton_nonempty i)
    ⟨j,show j ∉ ({i}:Finset ι) by simpa only [mem_singleton]⟩

theorem ProperSums.collect (p : ProperSums x) (P : Grouping ι d) :
    ProperSums (P.collect x) := by
  refine ⟨(P.collect_total x).trans p.total,?_⟩
  rintro I ⟨j,hj⟩ ⟨k,hk⟩
  obtain ⟨i,hi⟩ := P.onto j
  obtain ⟨r,hr⟩ := P.onto k
  rw [show (∑ j ∈ I, P.collect x j) = ∑ i with P.idx i ∈ I, x i from
    sum_fiberwise_eq_sum_filter univ I P.idx x]
  apply p.nz
  · exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ hj⟩⟩
  exact ⟨r,fun h => hk (hr ▸ (mem_filter.mp h).2)⟩

def extend (z : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.cons (-(∑ i, z i)) z

theorem extend_total (z : Fin n → ℤ) : (∑ i, extend z i) = 0 := by
  simp only [Fin.sum_univ_succ,extend,Fin.cons_zero,Fin.cons_succ,neg_add_cancel]

theorem away (nz : Nondegenerate z) (I : Finset (Fin (n+1)))
    (hi : I.Nonempty) (far : (0 : Fin (n+1)) ∉ I) : ∑ i ∈ I, extend z i ≠ 0 := by
  let J := univ.filter fun i : Fin n => i.succ ∈ I
  have e : J.image Fin.succ = I := by
    ext i
    cases i using Fin.cases with
    | zero => simp [far]
    | succ i => simp [J]
  have ne : J.Nonempty := image_nonempty.mp (e.symm ▸ hi)
  rw [← e,sum_image (Fin.succ_injective n).injOn]
  simpa only [extend,Fin.cons_succ] using nz J ne

theorem proper (nz : Nondegenerate z) : ProperSums (extend z) := by
  refine ⟨extend_total z,?_⟩
  rintro I hi ⟨j,hj⟩
  by_cases e : (0 : Fin (n+1)) ∈ I
  · intro zero
    have h := sum_compl_add_sum I (extend z)
    rw [extend_total,zero,add_zero] at h
    exact away nz _ ⟨j,mem_compl.mpr hj⟩ (notMem_compl.mpr e) h
  exact away nz _ hi e

end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
