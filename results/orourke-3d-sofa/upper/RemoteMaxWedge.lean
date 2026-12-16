import RemoteWedges

/-!
# Extension without changing any pose

A maximum relative to the complete pose data includes every
connected enlargement allowed by the open wedge tests. No choice
of rotations or attaining translations enters the construction.
-/

namespace OrourkeSofa.Remote.MaxWedge

open Set Metric MeasureTheory PoseClass Limit FaceDiagonals
noncomputable section

def maximal (B : Set P) :=
  ∀ T, IsCompact T → IsConnected T → B ⊆ T → keeps B T → vol T ≤ vol B

variable {B C T : Set P} {M : ℝ} {x : P}

theorem ordinary (hm : 0 < M) (p : travels M B) (e : vol B = Margins.valueAt M) :
    maximal B := by
  rintro T c k _ h
  rw [e]
  exact le_csSup (Transfer.bounded hm) ⟨T,c,k,ClassMax.passage hm h p,rfl⟩

theorem relaxed (hm : 0 < M) (p : physicalContinuum M B)
    (e : vol B = LeftLimit.relaxedAt M) : maximal B := by
  rintro T c k _ h
  rw [e]
  exact (LeftLimit.maximum hm).1.2 ⟨T,c,k,ClassMax.trace hm h p,rfl⟩

theorem saturated (m : maximal B) : Saturation.saturated B := by
  rintro T ⟨c,k,h⟩ i
  exact m T c k i (fun _ hm => SafeCore.inherits hm h)

theorem extension (hm : 0 < M) (k : IsConnected B) (p : physicalContinuum M B) :
    ∃ C, IsCompact C ∧ IsConnected C ∧ B ⊆ C ∧ same B C ∧ maximal C := by
  obtain ⟨C,i,j⟩ := Containers.extend k
    (Containers.keeps_iff.mp (PoseClass.restrict (Subset.refl B)))
  have compact := Containers.compact_envelope hm p
  obtain ⟨u,v,w⟩ := Containers.part i compact
  have a := Containers.keeps_iff.mpr w
  refine ⟨C,u,v,j,⟨a,PoseClass.restrict j⟩,?_⟩
  rintro T _ b z g
  obtain ⟨q,h,rfl⟩ := i
  exact Grow.mono (b.2.subset_connectedComponentIn (z (mem_connectedComponentIn h))
    (Containers.keeps_iff.mp (compose a g))) u

theorem exact_extension (m : maximal B) (c : IsCompact B)
    (e : Grow.piece (B ∪ Wedges.core B) T) (i : B ⊆ T) : T ⊆ B := by
  intro x hx
  by_contra bad
  have h := (e.2.2 hx).resolve_left bad
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (((Wedges.opened B).inter c.isClosed.isOpen_compl).mem_nhds
      (show x ∈ Wedges.core B ∩ Bᶜ from ⟨h,bad⟩))
  have w := Grow.attach e hx hr.le
    ((sub.trans inter_subset_left).trans subset_union_right)
  have g := m _ w.1 w.2.1 (i.trans subset_union_left) (Wedges.inherit_all w.2.2)
  have j : Disjoint B (closedBall x r) := disjoint_left.mpr fun _ y z => (sub z).2 y
  have a : vol (B ∪ closedBall x r) ≤ vol B :=
    (Grow.mono (union_subset_union i (Subset.refl _)) w.1).trans g
  have p := Grow.add_ball c x hr.le
  rw [Set.disjoint_iff_inter_eq_empty.mp j,show vol ∅ = 0 by simp [vol]] at p
  linarith only [p,a,show 0 < (2*r)^3 by positivity]

theorem filled (m : maximal B) (c : IsCompact B) (k : IsConnected B)
    (hx : x ∈ B) (h : x ∈ Wedges.core B) : x ∈ interior B := by
  obtain ⟨r,b,s⟩ := nhds_basis_closedBall.mem_iff.mp ((Wedges.opened B).mem_nhds h)
  have t := Grow.attach (U:=B ∪ Wedges.core B) ⟨c,k,subset_union_left⟩ hx b.le
    (s.trans subset_union_right)
  have u := exact_extension m c t subset_union_left
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (closedBall_mem_nhds x b)
    (subset_union_right.trans u))

theorem missing (m : maximal B) (c : IsCompact B) (k : IsConnected B)
    (hx : x ∈ frontier B) : ∃ d, faceStep d ∧ ∀ q ∈ B, ¬Wedges.cone d x q := by
  by_contra! h
  exact hx.2 (filled m c k (c.isClosed.closure_eq ▸ hx.1) (Wedges.sufficient _ h))

def hull (B : Set P) := B ∪ Wedges.cones B

theorem same_poses (B : Set P) : same B (hull B) :=
  ⟨Wedges.inherit_all (union_subset_union (Subset.refl B) (Wedges.sufficient _)),
    PoseClass.restrict subset_union_left⟩

theorem fixed (m : maximal B) (c : IsCompact B) (k : IsConnected B)
    (hc : IsCompact T) (i : B ⊆ T) (j : T ⊆ hull B) (p : x ∈ B) :
    connectedComponentIn T x = B := by
  obtain ⟨u,v,w⟩ := Containers.part (show Containers.component T (connectedComponentIn T x)
    from ⟨x,i p,rfl⟩) hc
  have sub := k.2.subset_connectedComponentIn p i
  exact Subset.antisymm (exact_extension m c ⟨u,v,(w.trans j).trans
    (union_subset_union (Subset.refl _) (Wedges.sufficient _))⟩ sub) sub

#print axioms ordinary
#print axioms relaxed
#print axioms saturated
#print axioms extension
#print axioms exact_extension
#print axioms filled
#print axioms missing
#print axioms same_poses
#print axioms fixed

end
end OrourkeSofa.Remote.MaxWedge
