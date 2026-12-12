module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Connected.PathConnected

/-!
# When a connected trace gives a finite sequence of labeled paths

Both labels are compact subspaces of a Hausdorff space. A passage is a
finite chain of paths within one label at a time. We separate two compact
sets of marks by clopens in each label, then glue the two separations on
the common part of the trace. See REMOTE_CONTACTS.md.
-/

open Set Relation

@[expose] public section

namespace OrourkeSofa.Labels

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Compact subsets with no component joining them can be separated
by a single clopen. No local connectedness hypothesis is needed. -/
lemma separate [CompactSpace X] {F G : Set X} (hf : IsClosed F) (hg : IsClosed G)
    (miss : ∀ x ∈ F, Disjoint G (connectedComponent x)) :
    ∃ U : Set X, IsClopen U ∧ F ⊆ U ∧ Disjoint G U := by
  have around : ∀ x : F, ∃ V : Set X, IsClopen V ∧ x.val ∈ V ∧ Disjoint G V := by
    intro x
    have h := miss x x.property
    rw [connectedComponent_eq_iInter_isClopen] at h
    obtain ⟨s,hs⟩ := hg.isCompact.elim_finite_subfamily_closed _
      (fun t : { t : Set X // IsClopen t ∧ x.val ∈ t } => t.2.1.isClosed) h
    exact ⟨⋂ t ∈ s, t.val, isClopen_biInter_finset (fun t _ => t.2.1),
      mem_iInter₂.mpr (fun t _ => t.2.2),hs⟩
  choose V hv using around
  obtain ⟨s,hs⟩ := hf.isCompact.elim_finite_subcover V (fun x => (hv x).1.isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hv ⟨x,hx⟩).2.1⟩)
  refine ⟨⋃ x ∈ s, V x,isClopen_biUnion_finset (fun t _ => (hv t).1),hs,?_⟩
  refine disjoint_left.mpr ?_
  intro x hx hx'
  obtain ⟨t,_,ht⟩ := mem_iUnion₂.mp hx'
  exact disjoint_left.mp (hv t).2.2 hx ht

/-- The separation of marks on just one compact label, expressed in
the ambient space. Marks outside the label are ignored. -/
lemma split_label {A F G : Set X} (ha : IsCompact A) (hf : IsClosed F) (hg : IsClosed G)
    (miss : ∀ p ∈ A, p ∈ F → ∀ q ∈ A, q ∈ G → q ∉ connectedComponentIn A p) :
    ∃ U V : Set X, IsClosed U ∧ IsClosed V ∧ U ∪ V = A ∧
      Disjoint U V ∧ Disjoint G U ∧ Disjoint F V := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp ha
  obtain ⟨D,hd,hfD,hgD⟩ := separate (hf.preimage (continuous_subtype_val (p := (· ∈ A))))
    (hg.preimage continuous_subtype_val) (by
      intro p hp
      refine disjoint_left.mpr ?_
      intro q hq h
      apply miss p p.property hp q q.property hq
      rw [connectedComponentIn_eq_image p.property]
      exact ⟨q,h,rfl⟩)
  refine ⟨Subtype.val '' D,Subtype.val '' Dᶜ,
    (hd.isClosed.isCompact.image continuous_subtype_val).isClosed,
    (hd.compl.isClosed.isCompact.image continuous_subtype_val).isClosed,?_,?_,?_,?_⟩
  · rw [← image_union,union_compl_self,image_univ,Subtype.range_coe]
  · refine disjoint_left.mpr ?_
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,h⟩
    have he : q = p := Subtype.ext h
    exact hq (he.symm ▸ hp)
  · refine disjoint_left.mpr ?_
    rintro _ h ⟨p,hp,rfl⟩
    exact disjoint_left.mp hgD (show p ∈ Subtype.val ⁻¹' G from h) hp
  · refine disjoint_left.mpr ?_
    rintro _ h ⟨p,hp,rfl⟩
    exact hp (hfD (a:=p) h)

/-- Reachability allows only finitely many changes of label. -/
def chain (A B : Set X) (p q : X) : Prop :=
  ReflTransGen (fun x y => JoinedIn A x y ∨ JoinedIn B x y) p q

def Good (A : Set X) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, q ∈ connectedComponentIn A p → JoinedIn A p q

/-- If the trace is connected, reachability cannot be separated on
its switch set. Use the two endpoint marks to force both colors. -/
theorem chain_of_closed_parts {A B S : Set X} {x y : X}
    (ha : IsCompact A) (hb : IsCompact B) (a : Good A) (b : Good B)
    (hS : IsPreconnected S) (sub : S ⊆ A ∪ B) (hx : x ∈ S) (hy : y ∈ S)
    (yes : IsClosed {p | p ∈ S ∩ (A ∩ B) ∧ chain A B x p})
    (no : IsClosed {p | p ∈ S ∩ (A ∩ B) ∧ ¬ chain A B x p}) :
    chain A B x y := by
  by_contra fail
  let F := {p | p ∈ S ∩ (A ∩ B) ∧ chain A B x p} ∪ {x}
  let G := {p | p ∈ S ∩ (A ∩ B) ∧ ¬ chain A B x p} ∪ {y}
  have f : IsClosed F := yes.union isClosed_singleton
  have g : IsClosed G := no.union isClosed_singleton
  have reach : ∀ p ∈ F, chain A B x p := by
    rintro p (h|h)
    · exact h.2
    · rw [mem_singleton_iff] at h
      subst p
      exact .refl
  have reject : ∀ p ∈ G, ¬ chain A B x p := by
    rintro p (h|h)
    · exact h.2
    · rw [mem_singleton_iff] at h
      subst p
      exact fail
  obtain ⟨U,V,u,v,huv,sep,gu,fv⟩ := split_label ha f g
    (fun p hp h q hq h' same => reject q h' ((reach p h).tail (Or.inl (a p hp q hq same))))
  obtain ⟨W,Z,w,z,hwz,sep',gw,fz⟩ := split_label hb f g
    (fun p hp h q hq h' same => reject q h' ((reach p h).tail (Or.inr (b p hp q hq same))))
  have cov : S ⊆ (U ∪ W) ∪ (V ∪ Z) := by
    intro p hp
    have h := sub hp
    rw [← huv,← hwz] at h
    rcases h with (h|h)|(h|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hd : S ∩ ((U ∪ W) ∩ (V ∪ Z)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro p ⟨hp,h,k⟩
    have both : p ∈ S ∩ (A ∩ B) := by
      rw [← huv,← hwz]
      refine ⟨hp,?_⟩
      rcases h with h|h <;> rcases k with k|k
      · exact (disjoint_left.mp sep h k).elim
      · exact ⟨Or.inl h,Or.inr k⟩
      · exact ⟨Or.inr k,Or.inl h⟩
      · exact (disjoint_left.mp sep' h k).elim
    by_cases hreach : chain A B x p
    · have hpF : p ∈ F := Or.inl ⟨both,hreach⟩
      exact k.elim (disjoint_left.mp fv hpF) (disjoint_left.mp fz hpF)
    · have hpG : p ∈ G := Or.inl ⟨both,hreach⟩
      exact h.elim (disjoint_left.mp gu hpG) (disjoint_left.mp gw hpG)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _ (u.union w)
      (v.union z) cov hd with h|h
  · have mem : y ∈ G := Or.inr rfl
    exact (h hy).elim (disjoint_left.mp gu mem) (disjoint_left.mp gw mem)
  · have mem : x ∈ F := Or.inr rfl
    exact (h hx).elim (disjoint_left.mp fv mem) (disjoint_left.mp fz mem)

omit [T2Space X] in
/-- If a predicate is constant on each of finitely many closed sets
covering K then its restriction to K is closed. -/
lemma finite_colors {ι : Type*} [Finite ι] {K : Set X} (hk : IsClosed K)
    (C : ι → Set X) (hc : ∀ i, IsClosed (C i)) (cov : K ⊆ ⋃ i, C i)
    (f : X → Prop) (mono : ∀ i, ∀ p ∈ C i, ∀ q ∈ C i, f p → f q) :
    IsClosed {p | p ∈ K ∧ f p} := by
  let D := {i | ∃ p ∈ C i, f p}
  have he : {p | p ∈ K ∧ f p} = K ∩ ⋃ i : D, C i.val := by
    ext p
    constructor
    · rintro ⟨hp,hf⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hp)
      exact ⟨hp,mem_iUnion.mpr ⟨⟨i,p,hi,hf⟩,hi⟩⟩
    · rintro ⟨hp,hd⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hd
      obtain ⟨q,hq,hf⟩ := i.property
      exact ⟨hp,mono i.val q hq p hi hf⟩
  rw [he]
  exact hk.inter (isClosed_iUnion_of_finite (fun i => hc i.val))

/-- A finite covering family of single-label components suffices,
even if the entire label spaces have infinitely many components. -/
theorem finite_switch_cover {ι : Type*} [Finite ι] {A B S : Set X} {x y : X}
    (ha : IsCompact A) (hb : IsCompact B) (a : Good A) (b : Good B)
    (hS : IsConnected S) (hs : IsClosed S) (sub : S ⊆ A ∪ B)
    (hx : x ∈ S) (hy : y ∈ S) (C : ι → Set X) (hc : ∀ i, IsClosed (C i))
    (cov : S ∩ (A ∩ B) ⊆ ⋃ i, C i)
    (joins : ∀ i, ∀ p ∈ C i, ∀ q ∈ C i, JoinedIn A p q ∨ JoinedIn B p q) :
    chain A B x y := by
  have hk := hs.inter (ha.isClosed.inter hb.isClosed)
  apply chain_of_closed_parts ha hb a b hS.2 sub hx hy
  · exact finite_colors hk C hc cov (chain A B x)
      (fun i p hp q hq h => h.tail (joins i p hp q hq))
  · exact finite_colors hk C hc cov (fun p => ¬chain A B x p)
      (fun i p hp q hq h hq' => h (hq'.tail (joins i q hq p hp)))

end OrourkeSofa.Labels
