import RemoteFiveLines
import RemoteMaxWedge
import RemoteVisibility

/-!
# Intersecting directional shadows

Meeting every closed right-angle wedge preserves all poses.
Meeting every open wedge also puts the added points in an open
set of safe material. These lead to different recovery statements.
-/

namespace OrourkeSofa.Remote.Views

open Set Matrix FiveLines PoseClass CompactFamily
noncomputable section

variable {D B T : Set P} {p k : P} {i j : Fin 3} {R : Mat}

def views (D B : Set P) := {p | ∀ k ∈ D, p ∈ Visibility.hit k B}

def weak (D : Set P) :=
  ∀ a b : P, a ≠ 0 → b ≠ 0 → a ⬝ᵥ b = 0 → ∃ k ∈ D, 0 ≤ a ⬝ᵥ k ∧ 0 ≤ b ⬝ᵥ k

theorem relax (d : covers D) : weak D := by
  intro a b ha hb h
  obtain ⟨k,i,g,f⟩ := d a b ha hb h
  exact ⟨k,i,g.le,f.le⟩

theorem contains (D B : Set P) : B ⊆ views D B :=
  fun _ h _ _ => ⟨0,le_rfl,by simpa using h⟩

theorem closed (c : IsCompact B) (nz : (0:P) ∉ D) : IsClosed (views D B) := by
  simp only [views,ofPred_forall]
  exact isClosed_iInter fun k => isClosed_iInter fun h =>
    Visibility.ray_closed c (fun e => nz (e ▸ h))

theorem through (c : IsCompact B) (h : k ≠ 0) :
    Visibility.hit k (frontier B) = Visibility.hit k B := by
  apply Subset.antisymm
  · rintro _ ⟨t,a,b⟩
    exact ⟨t,a,c.isClosed.closure_eq ▸ b.1⟩
  · rintro p ⟨t,a,b⟩
    by_cases z : p+t • k ∈ interior B
    · obtain ⟨u,r,f⟩ := ray_hit c z h
      exact ⟨t+u,add_nonneg a r.le,by rwa [add_smul,← add_assoc]⟩
    exact ⟨t,a,subset_closure b,z⟩

theorem boundary (c : IsCompact B) (nz : (0:P) ∉ D) :
    views D (frontier B) = views D B := by
  ext p
  exact forall_congr' fun k => forall_congr' fun i =>
    by rw [through c (show k ≠ 0 from fun e => nz (e ▸ i))]

theorem row (h : R ∈ SO) (i : Fin 3) : R i ≠ 0 := by
  intro e
  have a := Wedges.rows h i i
  simp [e] at a

theorem witness (d : weak D) (h : R ∈ SO) (hp : p ∈ views D B) (e : i ≠ j) :
    ∃ q ∈ B, (R *ᵥ q) i ≤ (R *ᵥ p) i ∧ (R *ᵥ p) j ≤ (R *ᵥ q) j := by
  obtain ⟨k,l,a,b⟩ := d (-R i) (R j) (neg_ne_zero.mpr (row h i)) (row h j)
    (by simp [Wedges.rows h,e])
  rw [neg_dotProduct] at a
  obtain ⟨t,r,v⟩ := hp k l
  refine ⟨_,v,?_⟩
  simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos r (neg_nonneg.mp a)),
    le_add_of_nonneg_right (mul_nonneg r b)⟩

theorem translated (d : weak D) {g : MatrixPose} (h : g.1 ∈ SO)
    (hp : p ∈ views D B) (e : i ≠ j) :
    ∃ q ∈ B, (applyPose g q) i ≤ (applyPose g p) i ∧ (applyPose g p) j ≤ (applyPose g q) j := by
  obtain ⟨q,l,a,b⟩ := witness d h hp e
  exact ⟨q,l,add_le_add_left a _,add_le_add_left b _⟩

theorem point (d : weak D) {g : MatrixPose} {M : ℝ} (hg : g.1 ∈ SO) (hm : 0 < M)
    (hp : p ∈ views D B) :
    (enters B g → inlet (applyPose g p)) ∧
    (exits M B g → outlet M (applyPose g p)) ∧
    (g ∈ legal M B → corridor M (applyPose g p)) := by
  obtain ⟨u,hu,f,g₁⟩ := translated d hg hp (show (0:Fin 3) ≠ 1 by decide)
  obtain ⟨v,hv,j,l⟩ := translated d hg hp (show (1:Fin 3) ≠ 2 by decide)
  obtain ⟨w,hw,m,n⟩ := translated d hg hp (show (2:Fin 3) ≠ 0 by decide)
  refine ⟨fun e => ⟨n.trans (e _ hw).1,(e _ hv).2.1.trans j,
    g₁.trans (e _ hu).2.2.1,(e _ hw).2.2.2.1.trans m,l.trans (e _ hv).2.2.2.2⟩,
    fun e => ⟨(e _ hu).1.trans f,n.trans (e _ hw).2.1,(e _ hv).2.2.1.trans j,
    g₁.trans (e _ hu).2.2.2.1,(e _ hw).2.2.2.2.trans m⟩,fun e => ?_⟩
  obtain ⟨_,_,z,_,r,_⟩ := (corridor_iff_pos hm _).mp (e.2 _ hu)
  obtain ⟨_,y,_,_,_,s⟩ := (corridor_iff_pos hm _).mp (e.2 _ hv)
  obtain ⟨o,_,_,a,_,_⟩ := (corridor_iff_pos hm _).mp (e.2 _ hw)
  exact (corridor_iff_pos hm _).mpr ⟨n.trans o,y.trans j,g₁.trans z,a.trans m,
    r.imp (fun e => e.trans f) (fun e => g₁.trans e),
    s.imp (fun e => e.trans j) (fun e => l.trans e)⟩

theorem equivalent (d : weak D) (B : Set P) : same B (views D B) :=
  ⟨fun _ hm => ⟨fun _ e => ⟨e.1,fun _ i => (point d e.1 hm i).2.2 e⟩,
    fun _ a e _ i => (point d a hm i).1 e,fun _ a e _ i => (point d a hm i).2.1 e⟩,
    PoseClass.restrict (contains _ _)⟩

theorem compact (d : weak D) (nz : (0:P) ∉ D) (c : IsCompact B) :
    IsCompact (views D B) := by
  obtain ⟨L,b⟩ := c.exists_bound_of_continuousOn continuous_id.continuousOn
  have a (p : P) (hp : p ∈ B) (i) : -L ≤ p i ∧ p i ≤ L :=
    abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm p i).trans (b p hp)))
  refine (show IsCompact (cube L) from isCompact_Icc).of_isClosed_subset (closed c nz) ?_
  intro p hp
  obtain ⟨u,hu,f,g⟩ := witness d SO.one_mem hp (show (0:Fin 3) ≠ 1 by decide)
  obtain ⟨v,hv,j,l⟩ := witness d SO.one_mem hp (show (1:Fin 3) ≠ 2 by decide)
  obtain ⟨w,hw,m,n⟩ := witness d SO.one_mem hp (show (2:Fin 3) ≠ 0 by decide)
  simp only [one_mulVec] at f g j l m n
  constructor
  · intro i
    fin_cases i
    · exact (a u hu 0).1.trans f
    · exact (a v hv 1).1.trans j
    · exact (a w hw 2).1.trans m
  · intro i
    fin_cases i
    · exact n.trans (a w hw 0).2
    · exact g.trans (a u hu 1).2
    · exact l.trans (a v hv 2).2

theorem strict (d : covers D) (h : R ∈ SO) (hp : p ∈ views D B) (out : p ∉ B)
    (e : i ≠ j) : Wedges.seen B p R i j := by
  obtain ⟨k,l,a,b⟩ := d (-R i) (R j) (neg_ne_zero.mpr (row h i)) (row h j)
    (by simp [Wedges.rows h,e])
  rw [neg_dotProduct] at a
  obtain ⟨t,r,v⟩ := hp k l
  have z := r.lt_of_ne (fun z => out (by simpa [← z] using v))
  refine ⟨_,v,?_⟩
  simp only [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ⟨add_lt_of_neg_right _ (mul_neg_of_pos_of_neg z (neg_pos.mp a)),
    lt_add_of_pos_right _ (mul_pos z b)⟩

theorem safe (d : covers D) (B : Set P) : views D B ⊆ B ∪ Wedges.core B := by
  intro p hp
  by_cases h : p ∈ B
  · exact Or.inl h
  exact Or.inr fun _ r => ⟨strict d r hp h (by decide),strict d r hp h (by decide),
    strict d r hp h (by decide)⟩

#print axioms relax
#print axioms contains
#print axioms closed
#print axioms through
#print axioms boundary
#print axioms row
#print axioms witness
#print axioms translated
#print axioms point
#print axioms equivalent
#print axioms compact
#print axioms strict
#print axioms safe

end
end OrourkeSofa.Remote.Views
