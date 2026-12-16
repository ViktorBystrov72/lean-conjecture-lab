module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Rat.Cast.Order

/-!
# A partition with independent transversals

Let U be a positive-dimensional subspace of a coordinate space.
Partition its active coordinates into dim U nonempty classes so
that observing one coordinate in each class distinguishes every
vector in U. The choice of representatives may be arbitrary.

The construction kills one coordinate at a time. All coordinates
that become identically zero in the resulting kernel are placed
in the same class. No ordering by weights is involved.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Module

noncomputable section

variable {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {i j : ι} {n : ℕ}

/-- Inactive coordinates vanish on the whole space. -/
def Active (U : Submodule ℚ (ι → ℚ)) (i : ι) := ∃ x ∈ U, x i ≠ 0

def coord (U : Submodule ℚ (ι → ℚ)) (i : ι) : U →ₗ[ℚ] ℚ where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kill (U : Submodule ℚ (ι → ℚ)) (i : ι) : Submodule ℚ (ι → ℚ) :=
  (LinearMap.ker (coord U i)).map U.subtype

omit [Fintype ι] in
theorem kill_iff {x : ι → ℚ} : x ∈ kill U i ↔ x ∈ U ∧ x i=0 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.property,hy⟩
  rintro ⟨hx,hi⟩
  exact ⟨⟨x,hx⟩,hi,rfl⟩

theorem exists_active (h : 0 < finrank ℚ U) : ∃ i, Active U i := by
  by_contra! bad
  apply (Submodule.one_le_finrank_iff.mp h)
  apply eq_bot_iff.mpr
  intro x hx
  change x=0
  exact funext fun i => by_contra fun ne => bad i ⟨x,hx,ne⟩

omit [Fintype ι] in
theorem Active.surjective (h : Active U i) : Function.Surjective (coord U i) := by
  obtain ⟨x,hx,nz⟩ := h
  intro a
  refine ⟨(a/x i) • (⟨x,hx⟩:U),?_⟩
  change a/x i*x i = a
  exact div_mul_cancel₀ _ nz

theorem Active.drop (h : Active U i) : 1+finrank ℚ (kill U i)=finrank ℚ U := by
  have dim := (coord U i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h.surjective,finrank_top,finrank_self] at dim
  rwa [kill,Submodule.finrank_map_subtype_eq]

omit [Fintype ι] in
theorem inactive (U : Submodule ℚ (ι → ℚ)) (i : ι) : ¬Active (kill U i) i := by
  rintro ⟨x,hx,nz⟩
  exact nz (kill_iff.mp hx).2

omit [Fintype ι] in
theorem Active.up (h : Active (kill U i) j) : Active U j := by
  obtain ⟨x,hx,nz⟩ := h
  exact ⟨x,(kill_iff.mp hx).1,nz⟩

omit [Fintype ι] in
theorem Active.forces (h : Active U j) (gone : ¬Active (kill U i) j)
    {x : ι → ℚ} (hx : x ∈ U) (zero : x j=0) : x ∈ kill U i := by
  obtain ⟨y,hy,nz⟩ := h
  have van : y i • x - x i • y ∈ kill U i := by
    apply kill_iff.mpr
    exact ⟨U.sub_mem (U.smul_mem _ hx) (U.smul_mem _ hy),by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]⟩
  have eq : (y i • x - x i • y) j=0 := by_contra fun ne => gone ⟨_,van,ne⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,zero_sub,neg_eq_zero] at eq
  exact kill_iff.mpr ⟨hx,(mul_eq_zero.mp eq).resolve_right nz⟩

structure Flag (U : Submodule ℚ (ι → ℚ)) (f : ι → Fin (n+1)) : Prop where
  covers : ∀ j, ∃ i, Active U i ∧ f i=j
  determines : ∀ s : Fin (n+1) → ι, (∀ j, Active U (s j) ∧ f (s j)=j) →
    ∀ x ∈ U, (∀ j, x (s j)=0) → x=0

theorem flag (dim : finrank ℚ U = n+1) : ∃ f : ι → Fin (n+1), Flag U f := by
  classical
  induction n generalizing U with
  | zero =>
    obtain ⟨i,h⟩ := exists_active (U:=U) (by omega)
    have zero : kill U i = ⊥ := Submodule.finrank_eq_zero.mp (by have := h.drop; omega)
    refine ⟨fun _ => 0,fun j => ⟨i,h,by apply Fin.ext; omega⟩,?_⟩
    intro s pick x hx read
    have gone : ¬Active (kill U i) (s 0) := by
      rw [zero]
      simp [Active]
    have this := (pick 0).1.forces gone hx (read 0)
    rwa [zero,Submodule.mem_bot] at this
  | succ n ih =>
    obtain ⟨i,h⟩ := exists_active (U:=U) (by omega)
    obtain ⟨g,a⟩ := ih (U:=kill U i) (by have := h.drop; omega)
    let f : ι → Fin (n.succ+1) := fun u => if Active (kill U i) u then (g u).succ else 0
    refine ⟨f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨i,h,ite_eq_right (inactive U i)⟩
      | succ j =>
        obtain ⟨u,hu,rfl⟩ := a.covers j
        exact ⟨u,hu.up,ite_eq_left hu⟩
    intro s pick x hx read
    have gone : ¬Active (kill U i) (s 0) := by
      intro live
      have q := (pick 0).2
      simp [f,live] at q
    have mem := (pick 0).1.forces gone hx (read 0)
    refine a.determines (fun j => s j.succ) ?_ x mem (fun j => read j.succ)
    intro j
    have q := (pick j.succ).2
    unfold f at q
    split at q
    next live => exact ⟨live,Fin.succ_injective _ q⟩
    exact (Fin.succ_ne_zero j q.symm).elim

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
