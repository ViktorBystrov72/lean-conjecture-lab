module

public import ConjectureLab.CollatzSparseFrameStability
import Mathlib.Tactic.Linarith

/-!
# An exact finite criterion for semistability

A space defined by one vanishing sum per block has coordinate
bases obtained by deleting exactly one element of each block.
Thus every partition inequality is also necessary. This gives
both implications of a finite alternative for rational frames.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Module

noncomputable section

variable {ι : Type} [Fintype ι] {d n : ℕ}

namespace Grouping

variable (P : Grouping ι d)

def collect {M : Type} [AddCommMonoid M] (x : ι → M) (j : Fin (d+1)) : M :=
  ∑ i ∈ P.fiber j, x i

theorem collect_total {M : Type} [AddCommMonoid M] (x : ι → M) :
    (∑ j, P.collect x j) = ∑ i, x i :=
  sum_fiberwise univ P.idx x

def projection : (ι → ℚ) →ₗ[ℚ] (Fin (d+1) → ℚ) where
  toFun x := P.collect x
  map_add' x y := by
    funext j
    exact sum_add_distrib
  map_smul' c x := by
    funext j
    change (∑ i ∈ P.fiber j, c * x i) = c * ∑ i ∈ P.fiber j, x i
    rw [mul_sum]

def space := LinearMap.ker P.projection

theorem space_iff {x : ι → ℚ} : x ∈ P.space ↔ ∀ j, (∑ i ∈ P.fiber j, x i)=0 := by
  rw [space,LinearMap.mem_ker]
  exact ⟨fun h j => congrFun h j,fun h => funext h⟩

theorem balanced : Balanced P.space := by
  intro x h
  rw [← P.collect_total]
  exact sum_eq_zero fun j _ => (P.space_iff.mp h) j

theorem surjective : Function.Surjective P.projection := by
  classical
  intro y
  obtain ⟨s,h⟩ := P.onto.hasRightInverse
  refine ⟨fun i => ∑ j, if i=s j then y j else 0,?_⟩
  funext j
  change (∑ i ∈ P.fiber j, ∑ k, if i=s k then y k else 0) = y j
  rw [sum_comm]
  simp only [Grouping.mem,h _,sum_ite_eq',mem_univ,ite_true]

theorem dimension : d+1+finrank ℚ P.space = Fintype.card ι := by
  have h := P.projection.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr P.surjective,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_fin] at h
  exact h

variable {P} {I : Finset ι}

theorem omitted (b : CoordinateBasis P.space I) (j : Fin (d+1)) :
    ∃ i, P.idx i=j ∧ i∉I := by
  by_contra! bad
  let a : I → ℚ := fun i => if P.idx i=j then 1 else 0
  have z : ∑ i : I, a i • coord P.space i = 0 := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
    change (∑ i : I, (if P.idx i=j then (1:ℚ) else 0) * x.val i) = 0
    have eq : I.filter (fun i => P.idx i=j) = P.fiber j := by
      ext i
      rw [mem_filter,Grouping.mem]
      exact ⟨And.right,fun h => ⟨bad i h,h⟩⟩
    calc
      _ = ∑ i ∈ I, if P.idx i=j then x.val i else 0 := by
        rw [← sum_attach I,attach_eq_univ]
        simp only [ite_mul,one_mul,zero_mul]
      _ = 0 := by rw [← sum_filter,eq]; exact P.space_iff.mp x.property j
  obtain ⟨i,hi⟩ := P.onto j
  have e := Fintype.linearIndependent_iff.mp b.2 a z ⟨i,bad i hi⟩
  simp [a,hi] at e

variable [DecidableEq ι]

theorem basis_transversal (b : CoordinateBasis P.space I) :
    ∃ s : Fin (d+1) → ι, Function.RightInverse s P.idx ∧ Iᶜ = univ.image s := by
  choose s a c using omitted b
  have right : Function.RightInverse s P.idx := a
  refine ⟨s,right,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_compl.mpr (c j)
  rw [card_compl,b.1,card_image_of_injective _ right.injective,card_univ,
    Fintype.card_fin,← P.dimension]
  omega

theorem basis_bound (b : CoordinateBasis P.space I) (F : Frame ι) :
    -F.excess P ≤ ∑ i ∈ I, F.w i := by
  obtain ⟨s,a,e⟩ := basis_transversal b
  have h := sum_compl_add_sum I F.w
  rw [e,sum_image a.injective.injOn,F.total] at h
  have le : (∑ j, F.w (s j)) ≤ ∑ j, F.peak P j :=
    sum_le_sum (fun j _ => F.le_peak P (a j))
  unfold Frame.excess
  linarith only [h,le]

end Grouping

variable [DecidableEq ι] {L : Layout ι}

theorem Semistable.admits (ss : Semistable L) : Admits L := by
  intro k P
  obtain ⟨I,b,h⟩ := ss P.space P.balanced
  have e : (∑ v, -(L v).excess P) ≤ ∑ v, ∑ i ∈ I v, (L v).w i :=
    sum_le_sum (fun v _ => Grouping.basis_bound (b v).1 (L v))
  rw [sum_neg_distrib] at e
  exact neg_nonpos.mp (e.trans h)

theorem criterion [Nonempty ι] : Semistable L ↔ Admits L :=
  ⟨Semistable.admits,Admits.semistable⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
