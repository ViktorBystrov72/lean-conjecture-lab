import RemoteClassMax

/-!
# Reconstruction from the boundary by one prescribed direction

For a compact body every interior point can follow a ray up to
the first boundary point. In a saturated body no exterior point
can reach the boundary while remaining in its open core.
-/

namespace OrourkeSofa.Remote.Reconstruct

open Set Matrix Metric MeasureTheory Filter Topology SafeCore PoseClass Saturation
noncomputable section

variable {B T Z : Set P} {x d : P}

def sweep (d : P) (Z : Set P) : Set P :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ p+r • d ∈ Z ∧ ∀ t ∈ Ico 0 r, p+t • d ∈ core Z}

theorem base (Z : Set P) (d : P) : Z ⊆ sweep d Z := by
  intro p hp
  exact ⟨0,le_rfl,by simpa using hp,fun _ a => False.elim (a.2.not_ge a.1)⟩

theorem inside (Z : Set P) (d : P) : sweep d Z ⊆ Z ∪ core Z := by
  rintro p ⟨r,b,h,k⟩
  rcases eq_or_lt_of_le b with e|e
  · subst r
    exact Or.inl (by simpa using h)
  exact Or.inr (by simpa using k 0 ⟨le_rfl,e⟩)

theorem equivalent (Z : Set P) (d : P) : same Z (sweep d Z) :=
  ⟨fun _ h => inherits h (inside Z d),PoseClass.restrict (base Z d)⟩

theorem first (c : IsCompact B) (hd : d ≠ 0) (h : x ∈ interior B) :
    ∃ r : ℝ, 0 ≤ r ∧ x+r • d ∈ frontier B ∧ ∀ t ∈ Ico 0 r, x+t • d ∈ interior B := by
  let f := fun t : ℝ => x+t • d
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨a,b,e⟩ := ray_hit c h hd
  let V := Icc 0 a ∩ f ⁻¹' frontier B
  have v : IsCompact V := isCompact_Icc.inter_right (isClosed_frontier.preimage cf)
  obtain ⟨r,⟨⟨l,u⟩,g⟩,m⟩ := v.exists_isLeast ⟨a,⟨b.le,le_rfl⟩,e⟩
  refine ⟨r,l,g,?_⟩
  rintro t ⟨i,j⟩
  by_contra out
  have atZero : f 0 ∈ B := by simpa [f] using (interior_subset h)
  obtain ⟨s,hs,p,q⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a:=(0:ℝ)) (b:=t))
    _ _ (c.isClosed.preimage cf) (isOpen_interior.isClosed_compl.preimage cf)
    (fun t _ => (em (f t ∈ interior B)).imp (fun a => show f t ∈ B from interior_subset a) id)
    ⟨0,⟨le_rfl,i⟩,atZero⟩ ⟨t,⟨i,le_rfl⟩,out⟩
  exact (hs.2.trans_lt j).not_ge (m ⟨⟨hs.1,hs.2.trans (j.le.trans u)⟩,subset_closure p,q⟩)

theorem cover (c : IsCompact B) (hd : d ≠ 0) : B ⊆ sweep d (frontier B) := by
  intro x hx
  by_cases h : x ∈ interior B
  · obtain ⟨r,b,z,k⟩ := first c hd h
    refine ⟨r,b,z,fun t ht => ?_⟩
    have i := k t ht
    exact (enclosed c (interior_subset i)).resolve_left (fun a => a.2 i)
  exact base _ d ⟨subset_closure hx,h⟩

theorem touches (h : x ∈ sweep d Z) :
    ∃ K, Grow.piece (sweep d Z) K ∧ x ∈ K ∧ (K ∩ Z).Nonempty := by
  obtain ⟨r,b,e,f⟩ := h
  let g := fun t : ℝ => x+t • d
  have c : Continuous g := by unfold g; fun_prop
  refine ⟨g '' Icc 0 r,⟨isCompact_Icc.image c,
    (isConnected_Icc b).image _ c.continuousOn,?_⟩,
    ⟨0,⟨le_rfl,b⟩,by simp [g]⟩,g r,⟨r,⟨b,le_rfl⟩,rfl⟩,e⟩
  rintro _ ⟨t,⟨l,u⟩,rfl⟩
  refine ⟨r-t,sub_nonneg.mpr u,?_,?_⟩
  · unfold g
    rw [add_assoc,← add_smul,show t+(r-t) = r by ring]
    exact e
  · intro s hs
    simp only [g,add_assoc,← add_smul]
    exact f (t+s) ⟨add_nonneg l hs.1,by linarith [hs.2]⟩

theorem maximal (s : saturated B) (c : IsCompact B)
    (e : Grow.piece (B ∪ core B) T) (i : B ⊆ T) : T ⊆ B := by
  intro x hx
  by_contra bad
  have h := (e.2.2 hx).resolve_left bad
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ((opened B).mem_nhds h)
  have k := Grow.attach e hx hr.le (sub.trans subset_union_right)
  have m := s _ k (i.trans subset_union_left)
  have p := (isOpen_ball.sdiff c.isClosed).measure_pos volume
    (show (ball x r \ B).Nonempty from ⟨x,mem_ball_self hr,bad⟩)
  have a : ball x r \ B ⊆ (T ∪ closedBall x r) \ B :=
    fun _ y => ⟨Or.inr (ball_subset_closedBall y.1),y.2⟩
  have t := ENNReal.toReal_pos (p.trans_le (measure_mono a)).ne'
    (measure_ne_top_of_subset sdiff_subset (show volume (T ∪ closedBall x r) ≠ ⊤ from
      k.1.measure_ne_top))
  change 0 < volume.real ((T ∪ closedBall x r) \ B) at t
  rw [measureReal_sdiff (i.trans subset_union_left) c.measurableSet k.1.measure_ne_top] at t
  exact (sub_pos.mp t).not_ge m

theorem exact_sweep (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hd : d ≠ 0) : sweep d (frontier B) = B := by
  refine Subset.antisymm (fun p hp => ?_) (cover c hd)
  obtain ⟨T,⟨a,b,h⟩,j,q⟩ := touches hp
  have i : frontier B ⊆ B := frontier_subset_closure.trans_eq c.isClosed.closure_eq
  have t : T ⊆ B ∪ core B := (h.trans (inside _ d)).trans
    (union_subset_union i (core_sub (i.trans (PoseClass.inside B))))
  have u : IsConnected (T ∪ B) := IsConnected.union (q.mono (inter_subset_inter_right T i)) b k
  exact maximal s c ⟨a.union c,u,union_subset t subset_union_left⟩ subset_union_right (Or.inl j)


theorem linked (k : IsConnected Z) (d : P) : IsConnected (sweep d Z) := by
  obtain ⟨p,hp⟩ := k.nonempty
  refine ⟨⟨p,base _ _ hp⟩,isPreconnected_of_forall p ?_⟩
  intro x hx
  obtain ⟨T,⟨_,b,i⟩,a,t⟩ := touches hx
  exact ⟨T ∪ Z,union_subset i (base _ _),Or.inr hp,Or.inl a,(IsConnected.union t b k).2⟩

def fill (d : P) (Z : Set P) := closure (sweep d Z)

theorem valid (c : IsCompact Z) (k : IsConnected Z) (d : P) :
    IsCompact (fill d Z) ∧ IsConnected (fill d Z) ∧ same Z (fill d Z) :=
  ⟨(PoseClass.bounded c).of_isClosed_subset isClosed_closure (closure_mono (inside Z d)),
   (linked k d).closure,closed_extension (equivalent Z d).1,
    PoseClass.restrict ((base Z d).trans subset_closure)⟩

theorem known (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hd : d ≠ 0) : fill d (frontier B) = B := by
  rw [fill,exact_sweep s c k hd,c.isClosed.closure_eq]

#print axioms base
#print axioms inside
#print axioms equivalent
#print axioms first
#print axioms cover
#print axioms touches
#print axioms maximal
#print axioms exact_sweep
#print axioms linked
#print axioms valid
#print axioms known

end
end OrourkeSofa.Remote.Reconstruct
