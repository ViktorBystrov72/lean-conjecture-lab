module

public import ConjectureLab.Orourke.RemoteContinuum
public import ConjectureLab.Orourke.RemoteLabelPaths

/-!
# Lifting a connected compact family of matrix poses

A clopen separation upstairs can be made invariant under change of
quaternion sign. It would then separate the connected set downstairs.
This avoids assuming that a connected family contains a path.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Matrix

noncomputable section

section Lift

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
variable {A : Set X} {D : Set Y} {f : X → Y}

omit [T2Space X] [T2Space Y] in
lemma preimage_compact (ca : IsCompact A) (hf : ContinuousOn f A) (hd : IsClosed D) :
    IsCompact (A ∩ f ⁻¹' D) := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp ca
  have h : Continuous (fun x : A => f x) := continuousOn_iff_continuous_domRestrict.mp hf
  have he : Subtype.val '' ((fun x : A => f x) ⁻¹' D) = A ∩ f ⁻¹' D := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.property,ha⟩
    · exact fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← he]
  exact (hd.preimage h).isCompact.image continuous_subtype_val

/-- A double cover restricted to an arbitrary compact connected base.
The component of any chosen lift meets every fiber. -/
theorem lift_component (ca : IsCompact A) (hf : ContinuousOn f A)
    (conn : IsPreconnected (f '' A))
    (j : X → X) (hj : Continuous j) (inv : Function.Involutive j)
    (ja : MapsTo j A A) (same : ∀ x ∈ A, f (j x) = f x)
    (fib : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y ∨ x = j y)
    {x : X} (hx : x ∈ A) {t : Y} (ht : t ∈ f '' A) :
    ∃ y, f y = t ∧ Spans A x y := by
  let G := A ∩ f ⁻¹' {t}
  have cg : IsCompact G := preimage_compact ca hf isClosed_singleton
  by_contra fail
  have miss (a : X) (ha : a ∈ A) (he : a ∈ ({x} : Set X))
      (b : X) (_ : b ∈ A) (hb : b ∈ G) (inC : b ∈ connectedComponentIn A a) : False := by
    have ea : a = x := he
    subst a
    have cc : IsCompact (connectedComponentIn A x) := by
      let _ : CompactSpace A := isCompact_iff_compactSpace.mp ca
      rw [connectedComponentIn_eq_image hx]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    exact fail ⟨b,hb.2,_,cc,isConnected_connectedComponentIn_iff.mpr hx,
      connectedComponentIn_subset _ _,mem_connectedComponentIn hx,inC⟩
  obtain ⟨U,V,hu,hv,cover,dis,gu,xv⟩ :=
    Labels.split_label ca isClosed_singleton cg.isClosed miss
  have ua : U ⊆ A := cover ▸ subset_union_left
  have va : V ⊆ A := cover ▸ subset_union_right
  have dec (a : X) (ha : a ∈ A) : a ∈ U ∨ a ∈ V := (show a ∈ U ∪ V by rwa [cover])
  let W := V ∩ j ⁻¹' V
  have cw : IsCompact W := (ca.of_isClosed_subset hv va).inter_right (hv.preimage hj)
  have cu := (ca.of_isClosed_subset hu ua).image_of_continuousOn (hf.mono ua)
  have cw' := cw.image_of_continuousOn (hf.mono (inter_subset_left.trans va))
  have cov : f '' A ⊆ (f '' U) ∪ (f '' W) := by
    rintro _ ⟨a,ha,rfl⟩
    rcases dec a ha with p|p
    · exact Or.inl (mem_image_of_mem _ p)
    rcases dec (j a) (ja ha) with q|q
    · exact Or.inl ⟨_,q,same a ha⟩
    · exact Or.inr ⟨a,⟨p,q⟩,rfl⟩
  have start : (f '' A ∩ f '' U).Nonempty := ⟨_,mem_image_of_mem f hx,
    mem_image_of_mem f ((dec x hx).resolve_right (disjoint_left.mp xv rfl))⟩
  have stop : (f '' A ∩ f '' W).Nonempty := by
    obtain ⟨a,ha,hfa⟩ := ht
    have hv' (b : X) (h : b ∈ A) (e : f b = t) : b ∈ V :=
      (dec b h).resolve_left (disjoint_left.mp gu ⟨h,e⟩)
    exact ⟨t,⟨a,ha,hfa⟩,a,⟨hv' a ha hfa,hv' _ (ja ha) ((same a ha).trans hfa)⟩,hfa⟩
  obtain ⟨_,_,⟨a,ha,rfl⟩,b,hb,e⟩ := isPreconnected_closed_iff.mp conn _ _
    cu.isClosed cw'.isClosed cov start stop
  rcases fib b (va hb.1) a (ua ha) e with he|he
  · exact disjoint_left.mp dis ha (he ▸ hb.1)
  · have h : j b ∈ V := hb.2
    rw [he,inv] at h
    exact disjoint_left.mp dis ha h

end Lift

def flipSign (g : Pose) : Pose := (-g.1,g.2)

lemma flip_same (g : Pose) : project (flipSign g) = project g :=
  Prod.ext (matrix_neg _) rfl

lemma flip_involutive : Function.Involutive flipSign := fun g => by simp [flipSign]

lemma same_pose {v w : Pose} (hv : v.1 ∈ face) (hw : w.1 ∈ face)
    (e : project v = project w) : v = w ∨ v = flipSign w := by
  have h : matrixOf v.1 = matrixOf w.1 := congrArg (fun a : MatrixPose => a.1) e
  have k : v.2 = w.2 := congrArg (fun a : MatrixPose => a.2) e
  obtain ⟨i,hi⟩ := some_chart (matrixOf w.1)
  rcases rep_sign hv h hi with s|s <;> rcases rep_sign hw rfl hi with t|t
  · exact Or.inl (Prod.ext (s.symm.trans t) k)
  · exact Or.inr (Prod.ext (s.symm.trans t) k)
  · exact Or.inr (Prod.ext (by change v.1 = -w.1; rw [← t,s,neg_neg]) k)
  · exact Or.inl (Prod.ext (neg_injective (s.symm.trans t)) k)

variable {M : ℝ} {B : Set P} {g t : MatrixPose}

theorem lift_spans (hM : 6 ≤ M) (hw : Spans (legal M B) g t) (hi : g.1 = 1) :
    ∃ q ∈ face, matrixOf q = t.1 ∧ Spans (settings M B) (north,g.2) (q,t.2) := by
  obtain ⟨T,ct,kt,st,hg,ht⟩ := hw
  let H := face ×ˢ (Prod.snd '' T)
  let A := H ∩ project ⁻¹' T
  have ch : IsCompact H := face_compact.prod (ct.image continuous_snd)
  have fp : ContinuousOn project H :=
    (matrix_cont.comp (s:=H) continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      continuous_snd.continuousOn
  have ca : IsCompact A := preimage_compact ch fp ct.isClosed
  have onto : project '' A = T := by
    refine Subset.antisymm (fun _ h => ?_) ?_
    · obtain ⟨a,ha,rfl⟩ := h
      exact ha.2
    intro v hv
    obtain ⟨k,hk⟩ := some_chart v.1
    obtain ⟨hq,eq⟩ := rep_matrix (st hv).1 hk
    have e : project (rep k v.1,v.2) = v := Prod.ext eq rfl
    exact ⟨_,⟨⟨hq,mem_image_of_mem _ hv⟩,show project _ ∈ T by rw [e]; exact hv⟩,e⟩
  have start : (north,g.2) ∈ A := by
    have e : project (north,g.2) = g := Prod.ext (matrix_north.trans hi.symm) rfl
    exact ⟨⟨north_face,mem_image_of_mem _ hg⟩,show project _ ∈ T by rw [e]; exact hg⟩
  have flip : MapsTo flipSign A A := by
    intro v hv
    refine ⟨⟨face_neg hv.1.1,hv.1.2⟩,?_⟩
    change project (flipSign v) ∈ T
    rw [flip_same]
    exact hv.2
  obtain ⟨y,ey,hy⟩ := lift_component ca (fp.mono inter_subset_left) (by rw [onto]; exact kt.2)
    flipSign (continuous_fst.neg.prodMk continuous_snd) flip_involutive flip
    (fun v _ => flip_same v) (fun _ hv _ hu e => same_pose hv.1.1 hu.1.1 e) start
    (show t ∈ project '' A by rwa [onto])
  have sub : A ⊆ settings M B := by
    intro v hv
    have h := st (show project v ∈ T from hv.2)
    refine ⟨hv.1.1,?_⟩
    intro p hp
    have e := (corridor_iff hM _).mp (h.2 p hp)
    rwa [project_apply hv.1.1] at e
  refine ⟨y.1,hy.right.1.1,congrArg (fun a : MatrixPose => a.1) ey,?_⟩
  have e : y.2 = t.2 := congrArg (fun a : MatrixPose => a.2) ey
  rw [← e]
  obtain ⟨K,c,k,s,hx,hy'⟩ := hy
  exact ⟨K,c,k,s.trans sub,hx,hy'⟩

theorem identity_continuum (hM : 6 ≤ M) (hi : g.1 = 1) (ha : enters B g) (he : exits M B t)
    (hw : Spans (legal M B) g t) : continuum M B := by
  obtain ⟨q,hq,eq,h⟩ := lift_spans hM hw hi
  refine ⟨_,_,⟨rfl,?_⟩,?_,h⟩
  · intro p hp
    have e := ha p hp
    rw [← world_rep north_face (matrix_north.trans hi.symm)] at e
    exact ⟨e.1,e.2.2.1,e.2.2.2.2⟩
  · intro p hp
    rw [world_rep hq eq]
    exact ⟨(he p hp).1,(he p hp).2.2.1⟩

theorem align_continuum (hM : 6 ≤ M) (ha : enters B g) (he : exits M B t)
    (hw : Spans (legal M B) g t) : continuum M (rotated g.1 B) := by
  have hr := hw.left.1
  refine identity_continuum hM (g:=align g.1 g) (t:=align g.1 t) (right_rot hr) ?_ ?_
    (hw.map (align_cont g.1).continuousOn ?_)
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact ha x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact he x hx
  · intro v hv
    refine ⟨SO.mul_mem hv.1 (transpose_mem hr),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact hv.2 x hx

end
end OrourkeSofa.Remote.Limit
