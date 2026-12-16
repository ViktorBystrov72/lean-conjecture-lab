module

public import ConjectureLab.CollatzSparseFrameFlags
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Complementary coordinate bases on the sum-zero hyperplane

Apply the flag lemma to the full space of linear relations on W.
The all-ones relation makes every coordinate active. The surviving
coordinates after any choice of a transversal form a basis of W*.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Module

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {W : Submodule ℚ (ι → ℚ)} {I : Finset ι} {n : ℕ}

def relations (W : Submodule ℚ (ι → ℚ)) : Submodule ℚ (ι → ℚ) :=
  LinearMap.ker (W.dualRestrict.comp (dotProductEquiv ℚ ι).toLinearMap)

theorem relations_iff {u : ι → ℚ} :
    u ∈ relations W ↔ ∀ x ∈ W, ∑ i, u i*x i = 0 := by
  rw [relations,LinearMap.mem_ker]
  constructor
  · intro h x hx
    exact DFunLike.congr_fun h ⟨x,hx⟩
  intro h
  exact LinearMap.ext (fun x => h x.val x.property)

theorem relations_dim (W : Submodule ℚ (ι → ℚ)) :
    finrank ℚ W + finrank ℚ (relations W) = Fintype.card ι := by
  let f := W.dualRestrict.comp (dotProductEquiv ℚ ι).toLinearMap
  have sur : Function.Surjective f :=
    Subspace.dualRestrict_surjective.comp (dotProductEquiv ℚ ι).surjective
  have eq := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Subspace.dual_finrank_eq,finrank_pi] at eq
  exact eq

def Balanced (W : Submodule ℚ (ι → ℚ)) : Prop := ∀ x ∈ W, (∑ i, x i)=0

theorem Balanced.live (hw : Balanced W) (i : ι) : Active (relations W) i := by
  refine ⟨fun _ => 1,relations_iff.mpr ?_,one_ne_zero⟩
  intro x hx
  simpa using hw x hx

def CoordinateBasis (W : Submodule ℚ (ι → ℚ)) (I : Finset ι) : Prop :=
  I.card = finrank ℚ W ∧ LinearIndependent ℚ (fun i : I => coord W i)

theorem basis_of_unique (size : I.card=finrank ℚ W)
    (support : ∀ u ∈ relations W, (∀ i ∉ I, u i=0) → u=0) :
    CoordinateBasis W I := by
  refine ⟨size,Fintype.linearIndependent_iff.mpr ?_⟩
  intro a h j
  let u : ι → ℚ := fun i => if hi : i∈I then a ⟨i,hi⟩ else 0
  have van (i : ι) (hi : i∉I) : u i=0 := dite_eq_right hi
  have mem : u ∈ relations W := by
    apply relations_iff.mpr
    intro x hx
    have r := DFunLike.congr_fun h (⟨x,hx⟩:W)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.zero_apply] at r
    calc
      _ = ∑ i ∈ I, u i*x i := by
        symm
        apply sum_subset (subset_univ I)
        intro i _ hi
        rw [van i hi,zero_mul]
      _ = 0 := by
        rw [← sum_attach I,attach_eq_univ]
        have keep (i : I) : u i=a i := dite_eq_left i.property
        simp only [keep]
        exact r
  have eq := congrFun (support u mem van) j
  exact (show u j = a j from dite_eq_left j.property).symm.trans eq

theorem complementary {f : ι → Fin (n+1)} (hw : Balanced W)
    (hf : Flag (relations W) f) (dim : finrank ℚ (relations W)=n+1)
    {s : Fin (n+1) → ι} (pick : Function.RightInverse s f) :
    CoordinateBasis W (univ.image s)ᶜ := by
  apply basis_of_unique
  · have card := relations_dim W
    rw [card_compl,card_image_of_injective _ pick.injective,card_univ,Fintype.card_fin]
    omega
  intro u hu van
  apply hf.determines s (fun j => ⟨hw.live _,pick j⟩) u hu
  exact fun j => van _ (notMem_compl.mpr (mem_image_of_mem s (mem_univ j)))

theorem partition [Nonempty ι] (hw : Balanced W) :
    ∃ n : ℕ, finrank ℚ W + (n+1)=Fintype.card ι ∧
      ∃ f : ι → Fin (n+1), Function.Surjective f ∧
        ∀ s : Fin (n+1) → ι, Function.RightInverse s f → CoordinateBasis W (univ.image s)ᶜ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨v,hv,nz⟩ := hw.live i
  have pos : 1 ≤ finrank ℚ (relations W) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro e
    rw [e,Submodule.mem_bot] at hv
    exact nz (congrFun hv _)
  obtain ⟨n,dim⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨f,hf⟩ := flag dim
  refine ⟨n,by have := relations_dim W; omega,f,?_,fun s hs => complementary hw hf dim hs⟩
  intro j
  obtain ⟨a,_,e⟩ := hf.covers j
  exact ⟨a,e⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
