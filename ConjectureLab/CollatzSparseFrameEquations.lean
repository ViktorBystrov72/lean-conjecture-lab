module

public import ConjectureLab.CollatzSparseFrameUnique
public import ConjectureLab.CollatzSparseHeightSource
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recovering the disjoint equations on the original coordinates

A block containing the adjoined negative sum yields a redundant
equation. Deleting it leaves exactly the codimension many nonempty
pairwise disjoint subsets. This is the rational three-place content
of the description in Evertse and Ferretti, Lemma 15.3.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {d n : ℕ} {L : Layout (Fin (n+1))}
  {T : Submodule ℚ (Fin (n+1) → ℚ)} {z : Fin n → ℤ}

def embed (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin (n+1) → ℚ) where
  toFun x := Fin.cons (-(∑ i, x i)) x
  map_add' x y := by
    funext j
    cases j using Fin.cases with
    | zero => simp [sum_add_distrib,add_comm]
    | succ j => rfl
  map_smul' c x := by
    funext j
    cases j using Fin.cases with
    | zero => simp [mul_sum]
    | succ j => rfl

theorem embed_total (x : Fin n → ℚ) : (∑ i, embed n x i)=0 := by
  rw [Fin.sum_univ_succ]
  exact neg_add_cancel _

theorem embed_succ (x : Fin n → ℚ) (i : Fin n) : embed n x i.succ = x i := rfl

theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  intro x y e
  exact funext fun i => congrFun e i.succ

theorem Balanced.range_embed (h : Balanced T) : T ≤ LinearMap.range (embed n) := by
  intro x hx
  refine ⟨fun i => x i.succ,?_⟩
  funext j
  cases j using Fin.cases with
  | zero =>
    have eq := h x hx
    rw [Fin.sum_univ_succ] at eq
    exact (eq_neg_of_add_eq_zero_left eq).symm
  | succ i => rfl

theorem Balanced.comap_dim (h : Balanced T) :
    finrank ℚ (T.comap (embed n)) = finrank ℚ T := by
  have eq := (Submodule.equivMapOfInjective (embed n) (embed_injective n)
    (T.comap (embed n))).finrank_eq
  rwa [Submodule.map_comap_eq_of_le h.range_embed] at eq

namespace Grouping

variable (P : Grouping (Fin (n+1)) d)

def rest : Finset (Fin (d+1)) := univ.erase (P.idx 0)

def slice (j : Fin (d+1)) : Finset (Fin n) := univ.filter fun i => P.idx i.succ = j

theorem rest_card : P.rest.card = d := by simp [rest]

theorem slice_mem {j : Fin (d+1)} {i : Fin n} :
    i∈P.slice j ↔ P.idx i.succ=j := by simp [slice]

theorem slice_nonempty {j : Fin (d+1)} (hj : j∈P.rest) : (P.slice j).Nonempty := by
  obtain ⟨i,hi⟩ := P.onto j
  cases i using Fin.cases with
  | zero => exact False.elim ((mem_erase.mp hj).1 hi.symm)
  | succ i => exact ⟨i,P.slice_mem.mpr hi⟩

theorem slice_disjoint {j k : Fin (d+1)} (ne : j≠k) :
    Disjoint (P.slice j) (P.slice k) := by
  apply disjoint_left.mpr
  intro i ij ik
  exact ne ((P.slice_mem.mp ij).symm.trans (P.slice_mem.mp ik))

theorem slice_sum {j : Fin (d+1)} (hj : j∈P.rest) (x : Fin n → ℚ) :
    P.collect (embed n x) j = ∑ i ∈ P.slice j, x i := by
  rw [collect,fiber,slice,sum_filter,sum_filter,Fin.sum_univ_succ,
    ite_eq_right (Ne.symm (mem_erase.mp hj).1),zero_add]
  simp only [embed_succ]

theorem slice_iff (x : Fin n → ℚ) :
    embed n x ∈ P.space ↔ ∀ j ∈ P.rest, (∑ i ∈ P.slice j, x i)=0 := by
  rw [P.space_iff]
  constructor
  · intro h j hj
    rw [← P.slice_sum hj]
    exact h j
  intro h
  have all (j) (hj : j∈P.rest) : P.collect (embed n x) j=0 :=
    (P.slice_sum hj x).trans (h j hj)
  intro j
  by_cases eq : j=P.idx 0
  swap
  · exact all _ (mem_erase.mpr ⟨eq,mem_univ _⟩)
  subst j
  have a := sum_erase_add univ (P.collect (embed n x)) (mem_univ (P.idx 0))
  unfold rest at all
  rw [P.collect_total,embed_total,sum_eq_zero all,zero_add] at a
  exact a

end Grouping

theorem Distinguished.equations (h : Distinguished L T) :
    ∃ S : Finset (Finset (Fin n)), S.card=codim T ∧ (∀ I ∈ S, I.Nonempty) ∧
      (∀ I ∈ S, ∀ J ∈ S, I≠J → Disjoint I J) ∧
      ∀ x, embed n x∈T ↔ ∀ I ∈ S, (∑ i ∈ I, x i)=0 := by
  obtain ⟨d,hd,P,_,rfl⟩ := h.blocks
  refine ⟨P.rest.image P.slice,?_,?_,?_,?_⟩
  · rw [card_image_of_injOn,P.rest_card,P.codim_eq]
    intro j hj k _ eq
    obtain ⟨i,hi⟩ := P.slice_nonempty hj
    exact (P.slice_mem.mp hi).symm.trans (P.slice_mem.mp (eq ▸ hi))
  · intro I hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact P.slice_nonempty hj
  · intro I hi J hj ne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact P.slice_disjoint (fun eq => ne (congrArg _ eq))
  intro x
  rw [P.slice_iff]
  simp only [forall_mem_image]

theorem Distinguished.disjoint (h : Distinguished L T) :
    ∃ S : Finset (Finset (Fin n)), S.card=n-finrank ℚ (T.comap (embed n)) ∧
      (∀ I ∈ S, I.Nonempty) ∧ (∀ I ∈ S, ∀ J ∈ S, I≠J → Disjoint I J) ∧
      ∀ x, x∈T.comap (embed n) ↔ ∀ I ∈ S, (∑ i ∈ I, x i)=0 := by
  rw [h.balanced.comap_dim]
  exact h.equations

theorem Distinguished.structured (h : Distinguished L T) : Structured (T.comap (embed n)) := by
  obtain ⟨S,c,ne,_,e⟩ := h.equations
  refine ⟨?_,S,e⟩
  intro top
  have pos : 0 < S.card := by rw [c]; exact Nat.sub_pos_of_lt h.proper
  obtain ⟨I,hi⟩ := card_pos.mp pos
  obtain ⟨i,mem⟩ := ne I hi
  let x := fun j : Fin n => if j=i then (1:ℚ) else 0
  have hx : x∈T.comap (embed n) := by rw [top]; exact Submodule.mem_top
  have z := (e x).mp hx I hi
  simp [x,mem] at z

theorem Distinguished.outside (h : Distinguished L T) (nz : Nondegenerate z) :
    embed n (rational z) ∉ T := nz.outside_space h.structured.equation

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
