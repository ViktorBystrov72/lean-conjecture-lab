import RemotePoseLift
import RemoteAxisTurns
import Mathlib.Topology.Connected.Clopen

/-!
# Passage through the interior of the feasible orientations

Interior is relative to SO(3). A connected set of interior orientations
suffices, even if the given set is not path connected. The resulting
path may use other feasible orientations.
-/

namespace OrourkeSofa.Remote.Interior

open Set Matrix PoseLift AxisTurns Filter Topology
noncomputable section

variable {B : Set P} {A R S : Mat} {M ε : ℝ} {D K : Set Mat}

def inside (D : Set Mat) : Set Mat :=
  {A | A ∈ SO ∧ D ∈ 𝓝[{R : Mat | R ∈ SO}] A}

theorem included : inside D ⊆ D := fun _ h => mem_of_mem_nhdsWithin h.1 h.2

theorem along_x (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty) {s : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, X (t*s)*R ∈ feasible M B) :
    linked M B R (X s*R) ∧ X s*R ∈ feasible M B := by
  have c : Continuous (fun t => X (t*s)*R) :=
    (X_cont.comp (continuous_id.mul continuous_const)).matrix_mul continuous_const
  have j : JoinedIn (row (feasible M B) 0 R) R (X s*R) := by
    refine JoinedIn.ofLine c.continuousOn (by simp [X_zero]) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨h t ht,fun p => ?_⟩
    rw [← mulVec_mulVec,keep_x]
  exact ⟨fixed_x hm hc hb j,j.target_mem.1⟩

theorem along_z (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty) {s : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, Z (t*s)*R ∈ feasible M B) :
    linked M B R (Z s*R) ∧ Z s*R ∈ feasible M B := by
  have c : Continuous (fun t => Z (t*s)*R) :=
    (Z_cont.comp (continuous_id.mul continuous_const)).matrix_mul continuous_const
  have j : JoinedIn (row (feasible M B) 2 R) R (Z s*R) := by
    refine JoinedIn.ofLine c.continuousOn (by simp [Z_zero]) (by simp) ?_
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨h t ht,fun p => ?_⟩
    rw [← mulVec_mulVec,keep_z]
  exact ⟨fixed_z hm hc hb j,j.target_mem.1⟩

def room (D : Set Mat) (S : Mat) (ε : ℝ) : Prop :=
  ∀ p q r s : ℝ, |p| < ε → |q| < ε → |r| < ε → |s| < ε →
    X s*(Z r*(X q*(Z p*S))) ∈ D

theorem wiggle (ha : A ∈ inside D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ S in 𝓝 A, S ∈ SO → room D S ε := by
  obtain ⟨U,hu,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ha.2
  let f := fun y : (ℝ × ℝ × ℝ × ℝ) × Mat =>
    X y.1.2.2.2*(Z y.1.2.2.1*(X y.1.2.1*(Z y.1.1*y.2)))
  have h : Continuous f := by
    have cx := X_cont
    have cz := Z_cont
    unfold f
    fun_prop
  have j : f ⁻¹' U ∈ 𝓝 ((0,0,0,0),A) := by
    apply (h.tendsto _)
    simpa [f,X_zero,Z_zero] using hu
  rw [nhds_prod_eq] at j
  obtain ⟨V,hv,_,hw,g⟩ := Filter.mem_prod_iff.mp j
  obtain ⟨ε,he,s⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε,he,?_⟩
  filter_upwards [hw] with S hs
  intro hr p q r t a b c d
  refine sub ⟨g (a:=((p,q,r,t),S)) ⟨s ?_,hs⟩,?_⟩
  · simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using
      And.intro a (And.intro b (And.intro c d))
  · exact SO.mul_mem (X_mem t) (SO.mul_mem (Z_mem r)
      (SO.mul_mem (X_mem q) (SO.mul_mem (Z_mem p) hr)))

theorem partial_turn {t s : ℝ} (hs : |s| < ε) (ht : t ∈ Icc (0:ℝ) 1) :
    |t*s| < ε := by
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt hs

theorem chain (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (h : room (feasible M B) S ε) {p q r s : ℝ}
    (a : |p| < ε) (b : |q| < ε) (c : |r| < ε) (d : |s| < ε) :
    linked M B S (X s*(Z r*(X q*(Z p*S)))) := by
  have e : |(0:ℝ)| < ε := by rw [abs_zero]; exact (abs_nonneg p).trans_lt a
  have j := along_z hm hc hb (R:=S) (s:=p) (fun t ht => by
    simpa only [X_zero,Z_zero,one_mul] using h _ _ _ _ (partial_turn a ht) e e e)
  have k := along_x hm hc hb (R:=Z p*S) (s:=q) (fun t ht => by
    simpa only [X_zero,Z_zero,one_mul] using h _ _ _ _ a (partial_turn b ht) e e)
  have l := along_z hm hc hb (R:=X q*(Z p*S)) (s:=r) (fun t ht => by
    simpa only [X_zero,one_mul] using h _ _ _ _ a b (partial_turn c ht) e)
  have m := along_x hm hc hb (R:=Z r*(X q*(Z p*S))) (s:=s)
    (fun t ht => h _ _ _ _ a b c (partial_turn d ht))
  exact PoseLift.trans j.1 (PoseLift.trans k.1 (PoseLift.trans l.1 m.1 l.2) k.2) j.2

theorem local_link (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (ha : A ∈ inside (feasible M B)) : ∀ᶠ S in 𝓝 A, S ∈ SO → linked M B A S := by
  obtain ⟨ε,he,h⟩ := wiggle ha
  obtain ⟨δ,hd,hl⟩ := exists_between he
  have lim : Tendsto (fun S : Mat => S*Aᵀ) (𝓝 A) (𝓝 1) := by
    simpa only [right_rot ha.1] using!
      (tendsto_id (x:=𝓝 A)).mul (tendsto_const_nhds (x:=Aᵀ))
  filter_upwards [h,lim.eventually (small_turns hd hl)] with S hs hr
  intro hS
  obtain ⟨u,v,w,a,b,c,e⟩ := hr (SO.mul_mem hS (transpose_mem ha.1))
  have eq : X w*(Z v*(X u*(Z δ*S))) = A := by
    simpa only [Matrix.mul_assoc,left_rot ha.1,mul_one,one_mul] using
      congrArg (fun T : Mat => T*A) e
  have l := chain hm hc hb (hs hS) (show |δ| < ε by rwa [abs_of_pos hd]) a b c
  rw [eq] at l
  exact PoseLift.symm l

theorem connected (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (hk : IsPreconnected K) (sub : K ⊆ inside (feasible M B)) (hr : R ∈ K) (hs : S ∈ K) :
    linked M B R S := by
  refine hk.induction₂ (linked M B) ?_ (fun _ _ _ _ j _ h g =>
    PoseLift.trans h g (included (sub j))) (fun _ _ _ _ h => PoseLift.symm h) hr hs
  intro A ha
  filter_upwards [(local_link hm hc hb (sub ha)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with T h ht
  exact h (sub ht).1

theorem crossing (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (hk : IsPreconnected K) (sub : K ⊆ inside (feasible M B))
    {g t : MatrixPose} (hg : g.1 ∈ K) (ht : t.1 ∈ K)
    (hi : enters B g) (he : exits M B t) : travels M B := by
  refine ⟨g,t,hi,he,connected hm hc hb hk sub hg ht g.2 t.2 ?_ ?_⟩
  · exact ⟨(sub hg).1,fun p hp => Or.inl (hi p hp)⟩
  · exact ⟨(sub ht).1,fun p hp => Or.inr (Or.inr (he p hp))⟩

theorem boundary (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (ht : ¬ travels M B) {g t : MatrixPose} (hi : enters B g) (he : exits M B t)
    {F : Set MatrixPose} (hk : IsPreconnected F) (sub : F ⊆ legal M B) (hg : g ∈ F) (hx : t ∈ F) :
    ∃ p ∈ F, p.1 ∈ feasible M B ∧ p.1 ∉ inside (feasible M B) := by
  by_contra! h
  refine ht (crossing hm hc hb (hk.image Prod.fst continuous_fst.continuousOn) ?_
    (mem_image_of_mem _ hg) (mem_image_of_mem _ hx) hi he)
  rintro _ ⟨p,hp,rfl⟩
  exact h p hp ⟨p.2,sub hp⟩

/-- A turn around a single axis may also start on the boundary.
Only the other end of the turn needs an interior neighborhood. -/
def accessible (D K : Set Mat) (A : Mat) : Prop :=
  ∃ f : Mat → Mat, ContinuousWithinAt f K A ∧ f A ∈ inside D ∧
    ∀ᶠ S in 𝓝[K] A, JoinedIn (row D 0 S) S (f S) ∨ JoinedIn (row D 2 S) S (f S)

theorem inside_accessible (sub : K ⊆ D) (h : A ∈ inside D) : accessible D K A := by
  refine ⟨id,continuousWithinAt_id,h,?_⟩
  filter_upwards [self_mem_nhdsWithin] with S hs
  exact Or.inl (JoinedIn.refl ⟨sub hs,fun _ => rfl⟩)

theorem access_link (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (ha : A ∈ K) (h : accessible (feasible M B) K A) :
    ∀ᶠ S in 𝓝[K] A, linked M B A S := by
  obtain ⟨f,cf,i,j⟩ := h
  have step : ∀ᶠ R in 𝓝[K] A, linked M B R (f R) ∧ f R ∈ feasible M B := by
    filter_upwards [j] with R hr
    rcases hr with x|z
    · exact ⟨fixed_x hm hc hb x,x.target_mem.1⟩
    · exact ⟨fixed_z hm hc hb z,z.target_mem.1⟩
  have first := step.self_of_nhdsWithin ha
  filter_upwards [step,cf.eventually (local_link hm hc hb i)] with S hs k
  obtain ⟨p,hp⟩ := hs.2
  exact PoseLift.trans first.1
    (PoseLift.trans (k hp.1) (PoseLift.symm hs.1) ⟨p,hp⟩) first.2

theorem accessible_crossing (hm : 0 < M) (hc : IsCompact B) (hb : B.Nonempty)
    (hk : IsPreconnected K) (sub : K ⊆ feasible M B)
    (access : ∀ A ∈ K, accessible (feasible M B) K A)
    {g t : MatrixPose} (hg : g.1 ∈ K) (ht : t.1 ∈ K)
    (hi : enters B g) (he : exits M B t) : travels M B := by
  have h : linked M B g.1 t.1 := hk.induction₂ (linked M B)
    (fun _ k => access_link hm hc hb k (access _ k))
    (fun _ _ _ _ k _ u v => PoseLift.trans u v (sub k))
    (fun _ _ _ _ u => PoseLift.symm u) hg ht
  obtain ⟨_,a⟩ := sub hg
  obtain ⟨_,b⟩ := sub ht
  exact ⟨g,t,hi,he,h g.2 t.2 ⟨a.1,fun p hp => Or.inl (hi p hp)⟩
    ⟨b.1,fun p hp => Or.inr (Or.inr (he p hp))⟩⟩

#print axioms included
#print axioms along_x
#print axioms along_z
#print axioms wiggle
#print axioms partial_turn
#print axioms chain
#print axioms local_link
#print axioms connected
#print axioms crossing
#print axioms boundary
#print axioms inside_accessible
#print axioms access_link
#print axioms accessible_crossing

end
end OrourkeSofa.Remote.Interior
