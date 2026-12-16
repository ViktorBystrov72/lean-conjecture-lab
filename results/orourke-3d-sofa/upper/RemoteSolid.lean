import RemoteProtectedSubset

/-!
# Finite unions of cubes with connected dense interior

The metric on P is the sup metric. First cover a continuum by
overlapping open cubes. A thin continuum through their centers
allows the closed cubes to be added one by one, stopping at any
prescribed positive volume. Closed marks of smaller volume can
be put in the interior of the result.
-/

namespace OrourkeSofa.Remote.Solid

open Set Filter Topology MeasureTheory Metric
noncomputable section

inductive Cubes : Set P → Prop
  | empty : Cubes ∅
  | attach {K : Set P} (h : Cubes K) (x : P) {r : ℝ} (hr : 0 < r) :
      Cubes (K ∪ closedBall x r)

structure Block (K : Set P) : Prop where
  cubes : Cubes K
  inside : IsConnected (interior K)
  dense : K ⊆ closure (interior K)

variable {B K Z U F : Set P} {x : P} {r v : ℝ}

theorem Cubes.compact (h : Cubes K) : IsCompact K := by
  induction h with
  | empty => exact isCompact_empty
  | attach _ x _ ih => exact ih.union (isCompact_closedBall x _)

theorem Cubes.null (h : Cubes K) : volume (frontier K) = 0 := by
  induction h with
  | empty => simp
  | @attach K _ x r _ ih =>
    exact measure_mono_null (frontier_union_subset _ _) (measure_union_null
      (measure_mono_null inter_subset_left ih)
      (measure_mono_null (inter_subset_right.trans frontier_closedBall_subset_sphere)
        (Shave.shell x r)))

theorem Block.connected (k : Block K) : IsConnected K :=
  k.inside.subset_closure interior_subset k.dense

theorem of_core {A : Set P} (c : Cubes K) (a : IsConnected A)
    (i : A ⊆ interior K) (j : K ⊆ closure A) : Block K :=
  ⟨c,a.subset_closure i (interior_subset.trans j),j.trans (closure_mono i)⟩

theorem Block.attach (k : Block K) (hx : x ∈ interior K) (hr : 0 < r) :
    Block (K ∪ closedBall x r) := by
  have h : IsConnected (interior K ∪ ball x r) :=
    IsConnected.union ⟨x,hx,mem_ball_self hr⟩ k.inside (isConnected_ball hr)
  refine of_core (k.cubes.attach x hr) h
    (interior_maximal (union_subset_union interior_subset ball_subset_closedBall)
      (isOpen_interior.union isOpen_ball)) ?_
  rw [closure_union,closure_ball x hr.ne']
  exact union_subset_union k.dense (Subset.refl _)

theorem many (f : F.Finite) (hr : 0 < r) : Cubes (⋃ x ∈ F, closedBall x r) := by
  induction F, f using Set.Finite.induction_on with
  | empty => simpa using Cubes.empty
  | @insert x S _ _ ih => simpa [union_comm] using ih.attach x hr

theorem connected_cover (k : IsConnected B) (hr : 0 < r) (f : F.Finite)
    (i : F ⊆ B) (s : B ⊆ ⋃ x ∈ F, ball x r) :
    Block (⋃ x ∈ F, closedBall x r) ∧ B ⊆ interior (⋃ x ∈ F, closedBall x r) := by
  let A := ⋃ x ∈ F, ball x r
  have j : A ⊆ interior (⋃ x ∈ F, closedBall x r) :=
    interior_maximal (iUnion₂_mono (fun _ _ => ball_subset_closedBall))
      (isOpen_biUnion fun _ _ => isOpen_ball)
  refine ⟨of_core (many f hr) ⟨k.nonempty.mono s,?_⟩ j ?_,s.trans j⟩
  · obtain ⟨a,ha⟩ := k.nonempty
    apply isPreconnected_of_forall a
    intro y hy
    obtain ⟨x,hx,mem⟩ := mem_iUnion₂.mp hy
    refine ⟨B ∪ ball x r,union_subset s (fun _ w => mem_iUnion₂.mpr ⟨x,hx,w⟩),
      Or.inl ha,Or.inr mem,?_⟩
    exact (IsConnected.union ⟨x,i hx,mem_ball_self hr⟩ k (isConnected_ball hr)).isPreconnected
  · apply iUnion₂_subset
    intro x hx
    rw [← closure_ball x hr.ne']
    exact closure_mono (fun _ w => mem_iUnion₂.mpr ⟨x,hx,w⟩)

theorem cover (c : IsCompact B) (k : IsConnected B) (o : IsOpen U) (i : B ⊆ U) :
    ∃ K, Block K ∧ B ⊆ interior K ∧ K ⊆ U := by
  obtain ⟨δ,hδ,j⟩ := c.exists_cthickening_subset_open o i
  obtain ⟨F,a,f,s⟩ := c.finite_cover_balls hδ
  obtain ⟨h,g⟩ := connected_cover k hδ f a s
  exact ⟨_,h,g,iUnion₂_subset fun _ hx => (closedBall_subset_cthickening (a hx) _).trans j⟩

theorem seed (c : IsCompact B) (k : IsConnected B) (o : IsOpen U) (i : B ⊆ U)
    (small : vol B < v) : ∃ K, Block K ∧ B ⊆ interior K ∧ K ⊆ U ∧ vol K < v := by
  have l : volume B < ENNReal.ofReal v := by
    rw [← ENNReal.toReal_lt_toReal c.measure_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans small.le)]
    exact small
  obtain ⟨O,s,a,w⟩ := B.exists_isOpen_lt_of_lt _ l
  obtain ⟨K,h,b,j⟩ := cover c k (o.inter a) (subset_inter i s)
  have t := (measure_mono (j.trans inter_subset_right)).trans_lt w
  rw [← ENNReal.toReal_lt_toReal h.cubes.compact.measure_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans small.le)] at t
  exact ⟨K,h,b,j.trans inter_subset_left,t⟩

theorem protected_seed (k : Block B) (o : IsOpen U) (i : B ⊆ U) (z : IsClosed Z)
    (j : Z ⊆ B) (l : vol Z < v) (h : v ≤ vol B) :
    ∃ K, Block K ∧ Z ⊆ interior K ∧ K ⊆ U ∧ vol K < v := by
  obtain ⟨T,⟨c,a,g⟩,e,w⟩ := ProtectedSubset.interval k.cubes.compact k.connected k.cubes.null
    z j le_rfl (l.le.trans h)
  obtain ⟨K,b,p,s,t⟩ := seed c a o (g.trans i) (w.trans_lt l)
  exact ⟨K,b,e.trans p,s,t⟩

theorem expand (c : Block K) (low : vol K < v) (i : K ⊆ U) (z : Z ⊆ interior K)
    (f : F.Finite) (a : F ⊆ interior K) (hr : 0 < r)
    (s : ∀ x ∈ F, closedBall x r ⊆ U) (high : v ≤ vol (⋃ x ∈ F, closedBall x r)) :
    ∃ L, Block L ∧ Z ⊆ interior L ∧ L ⊆ U ∧ vol L = v := by
  by_contra miss
  have aux (S : Set P) (sf : S.Finite) (si : S ⊆ F) :
      ∃ L, Block L ∧ K ⊆ L ∧ L ⊆ U ∧ vol L < v ∧ (⋃ x ∈ S, closedBall x r) ⊆ L := by
    induction S, sf using Set.Finite.induction_on with
    | empty => exact ⟨K,c,Subset.refl _,i,low,by simp⟩
    | @insert x S _ _ ih =>
      obtain ⟨hx,b⟩ := insert_subset_iff.mp si
      obtain ⟨L,j,u,w,h,d⟩ := ih b
      have p : x ∈ interior L := interior_mono u (a hx)
      have step : vol (L ∪ closedBall x r) < v := by
        by_contra! big
        have start : vol (L ∪ closedBall x 0) < v := by
          rw [closedBall_zero,union_eq_self_of_subset_right
            (singleton_subset_iff.mpr (interior_subset p))]
          exact h
        obtain ⟨t,ht,e⟩ := intermediate_value_Icc hr.le
          (Grow.volume_cont j.cubes.compact x r) ⟨start.le,big⟩
        have pos : 0 < t := ht.1.lt_of_ne (fun eq => start.ne (eq.symm ▸ e))
        exact miss ⟨_,j.attach p pos,z.trans (interior_mono (u.trans subset_union_left)),
          union_subset w ((closedBall_subset_closedBall ht.2).trans (s x hx)),e⟩
      refine ⟨_,j.attach p hr,u.trans subset_union_left,union_subset w (s x hx),step,?_⟩
      rw [biUnion_insert]
      exact union_subset subset_union_right (d.trans subset_union_left)
  obtain ⟨L,j,_,_,h,d⟩ := aux F f (Subset.refl _)
  exact h.not_ge (high.trans (Grow.mono d j.cubes.compact))

theorem fill (c : IsCompact B) (k : IsConnected B) (o : IsOpen U)
    (hr : 0 < r) (s : ∀ x ∈ B, closedBall x r ⊆ U)
    (z : IsClosed Z) (j : Z ⊆ B) (l : vol Z < v) (h : v ≤ vol B) :
    ∃ L, Block L ∧ Z ⊆ interior L ∧ L ⊆ U ∧ vol L = v ∧
      ∀ b ∈ B, ∃ x ∈ B, x ∈ interior L ∧ dist b x < r := by
  obtain ⟨F,a,f,g⟩ := c.finite_cover_balls hr
  let C := ⋃ x ∈ F, closedBall x r
  obtain ⟨block,e⟩ := connected_cover k hr f a g
  have i : C ⊆ U := iUnion₂_subset (fun x hx => s x (a hx))
  have b : B ⊆ C := e.trans interior_subset
  have t := h.trans (Grow.mono b block.cubes.compact)
  have m : vol (Z ∪ F) < v := by
    have w : volume (Z ∪ F) ≤ volume Z := by
      simpa [f.countable.measure_zero] using measure_union_le (μ:=volume) Z F
    exact (ENNReal.toReal_mono (c.of_isClosed_subset z j).measure_ne_top w).trans_lt l
  obtain ⟨K,p,q,u,w⟩ := protected_seed block o i (z.union f.isClosed)
    ((union_subset j a).trans b) m t
  obtain ⟨L,solid,keep,vL,eq⟩ := expand p w u q f (subset_union_right.trans q) hr
    (fun x hx => s x (a hx)) t
  refine ⟨L,solid,subset_union_left.trans keep,vL,eq,?_⟩
  intro y hy
  obtain ⟨x,hx,rho⟩ := mem_iUnion₂.mp (g hy)
  exact ⟨x,a hx,keep (Or.inr hx),rho⟩

#print axioms Cubes.compact
#print axioms Cubes.null
#print axioms Block.connected
#print axioms of_core
#print axioms Block.attach
#print axioms many
#print axioms connected_cover
#print axioms cover
#print axioms seed
#print axioms protected_seed
#print axioms expand
#print axioms fill

end
end OrourkeSofa.Remote.Solid
