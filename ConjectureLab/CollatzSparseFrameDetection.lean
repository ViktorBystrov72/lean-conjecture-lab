module

public import ConjectureLab.CollatzSparseFrameDual

/-!
# Detecting a vector by its coordinates

For a family of the right size, the dual basis condition is
equivalent to the vanishing test. This also covers the empty
basis of a zero-dimensional space.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module Finset

noncomputable section

variable {ι : Type} [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {I : Finset ι} {i : ι}

def Detects (W : Submodule ℚ (ι → ℚ)) (I : Finset ι) : Prop :=
  ∀ x ∈ W, (∀ i ∈ I, x i=0) → x=0

def readout (W : Submodule ℚ (ι → ℚ)) (I : Finset ι) : W →ₗ[ℚ] (I → ℚ) :=
  LinearMap.pi fun i => coord W i

omit [Fintype ι] in
theorem Detects.injective (h : Detects W I) : Function.Injective (readout W I) := by
  intro x y eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (W.sub_mem x.property y.property)
  intro i hi
  exact sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩)

theorem Detects.size (h : Detects W I) : finrank ℚ W ≤ I.card := by
  have le := LinearMap.finrank_le_finrank_of_injective h.injective
  rwa [finrank_pi,Fintype.card_coe] at le

theorem Detects.basis (h : Detects W I) (size : I.card=finrank ℚ W) :
    CoordinateBasis W I := by
  classical
  have onto : Function.Surjective (readout W I) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pi,Fintype.card_coe,size])).mp h.injective
  apply basis_of_unique size
  intro u hu supp
  funext j
  change u j=0
  by_cases hj : j∈I
  swap
  · exact supp _ hj
  obtain ⟨x,hx⟩ := onto (fun i => if i.val=j then 1 else 0)
  have eq (i : ι) (hi : i∈I) : x.val i = if i=j then 1 else 0 := congrFun hx ⟨i,hi⟩
  have a := relations_iff.mp hu x.val x.property
  rw [sum_eq_single j] at a
  · rw [eq j hj,ite_eq_left (rfl : j=j),mul_one] at a
    exact a
  · intro i _ ne
    by_cases hi : i∈I
    · rw [eq i hi,ite_eq_right ne,mul_zero]
    rw [supp _ hi,zero_mul]
  simp

theorem CoordinateBasis.detects (b : CoordinateBasis W I) : Detects W I := by
  intro x hx zero
  let f : Dual ℚ W →ₗ[ℚ] ℚ :=
    { toFun := fun u => u ⟨x,hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have top := b.2.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_coe,Subspace.dual_finrank_eq,b.1])
  have le : ⊤ ≤ LinearMap.ker f := by
    rw [← top]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact zero _ j.property
  exact funext fun i => (show coord W i ∈ LinearMap.ker f from le trivial)

omit [Fintype ι] in
theorem CoordinateBasis.active (b : CoordinateBasis W I) (hi : i∈I) : Active W i := by
  by_contra bad
  apply b.2.ne_zero ⟨i,hi⟩
  exact LinearMap.ext fun x => by_contra fun ne => bad ⟨x.val,x.property,ne⟩

variable [DecidableEq ι]

theorem CoordinateBasis.extend_active (a : Active W i) (b : CoordinateBasis (kill W i) I) :
    CoordinateBasis W (insert i I) := by
  have ni : i∉I := fun h => inactive W i (b.active h)
  have det : Detects W (insert i I) := by
    intro x hx eq
    exact b.detects _ (kill_iff.mpr ⟨hx,eq _ (mem_insert_self _ _)⟩)
      (fun _ hj => eq _ (mem_insert_of_mem hj))
  exact det.basis (by rw [card_insert_of_notMem ni,b.1,add_comm,a.drop])

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
