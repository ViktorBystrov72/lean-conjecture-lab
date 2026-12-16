import RemoteSaturation
import RemoteProtectedSubset

/-!
# Reducing volume while preserving the exact set of poses

All gaps, all legal placements and both arm predicates are kept
simultaneously, including at volume zero.
-/

namespace OrourkeSofa.Remote.PoseClass

open Set Matrix MeasureTheory Filter Topology SafeCore CompactFamily
noncomputable section

variable {B C T : Set P} {x : P} {M v : ℝ} {R : Mat}

/-- The following implication is required at each positive gap. -/
def keeps (B C : Set P) :=
  ∀ M : ℝ, 0 < M → legal M B ⊆ legal M C ∧
    (∀ g : MatrixPose, g.1 ∈ SO → enters B g → enters C g) ∧
    (∀ g : MatrixPose, g.1 ∈ SO → exits M B g → exits M C g)

def same (B C : Set P) := keeps B C ∧ keeps C B

theorem compose (a : keeps B C) (b : keeps C T) : keeps B T :=
  fun m h => ⟨(a m h).1.trans (b m h).1,
    fun g e k => (b m h).2.1 g e ((a m h).2.1 g e k),
    fun g e k => (b m h).2.2 g e ((a m h).2.2 g e k)⟩

theorem restrict (h : C ⊆ B) : keeps B C :=
  fun _ _ => ⟨fun _ g => ⟨g.1,fun _ k => g.2 _ (h k)⟩,
    fun _ _ e _ k => e _ (h k),fun _ _ e _ k => e _ (h k)⟩

theorem equal (h : same B C) (hm : 0 < M) (g : MatrixPose) (hg : g.1 ∈ SO) :
    legal M B = legal M C ∧ (enters B g ↔ enters C g) ∧ (exits M B g ↔ exits M C g) := by
  obtain ⟨a,b,c⟩ := h.1 M hm
  obtain ⟨d,e,f⟩ := h.2 M hm
  exact ⟨Subset.antisymm a d,⟨b g hg,e g hg⟩,⟨c g hg,f g hg⟩⟩

theorem ray_hit (hc : IsCompact B) (h : x ∈ interior B) {d : P} (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ frontier B := by
  let f := fun t : ℝ => x+t • d
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨L,b⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have a : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((L+‖x‖)/‖d‖))
  have p : 0 < u := (le_max_left _ _).trans_lt hu
  have out : f u ∉ interior B := by
    intro hi
    have l : ‖f u‖ ≤ L := b _ (interior_subset hi)
    have z := (div_lt_iff₀ a).mp ((le_max_right _ _).trans_lt hu)
    have i := norm_sub_le (f u) x
    rw [show f u-x = u • d by unfold f; abel,norm_smul,Real.norm_eq_abs,abs_of_pos p] at i
    linarith
  have atZero : f 0 ∈ interior B := by simpa [f] using h
  obtain ⟨t,ht,i,j⟩ := isPreconnected_closed_iff.mp (isPreconnected_Ici (a:=(0:ℝ)))
    _ _ (hc.isClosed.preimage cf) (isOpen_interior.isClosed_compl.preimage cf)
    (fun t _ => (em (f t ∈ interior B)).imp (fun e => show f t ∈ B from interior_subset e) id)
    ⟨0,show (0:ℝ) ≤ 0 from le_rfl,show f 0 ∈ B from interior_subset atZero⟩ ⟨u,p.le,out⟩
  change f t ∉ interior B at j
  change 0 ≤ t at ht
  refine ⟨t,lt_of_le_of_ne ht (fun e => j (e ▸ atZero)),?_⟩
  rw [hc.isClosed.frontier_eq]
  exact ⟨i,j⟩

theorem enclosed (hc : IsCompact B) : B ⊆ frontier B ∪ core (frontier B) := by
  intro p hp
  by_cases h : p ∈ interior B
  · right
    intro A hA
    let d := Aᵀ *ᵥ ![1,-1,1]
    have up : below 0 (A *ᵥ d) := by simp [d,mulVec_mulVec,right_rot hA,below]
    have ne : d ≠ 0 := fun e => by simp [e,below] at up
    obtain ⟨u,hu,i⟩ := ray_hit hc h ne
    obtain ⟨w,hw,j⟩ := ray_hit hc h (neg_ne_zero.mpr ne)
    exact ⟨_,j,_,i,(advanced up hw).2,(advanced up hu).1⟩
  exact Or.inl ⟨subset_closure hp,h⟩

theorem boundary_controls (hc : IsCompact B) (l : frontier B ⊆ T) (u : T ⊆ B) :
    same B T :=
  ⟨restrict u,compose (restrict l) (fun _ h => inherits h (enclosed hc))⟩

theorem reduce (hc : IsCompact B) (hb : IsConnected B) (z : volume (frontier B) = 0)
    (hv : 0 ≤ v) (l : v ≤ vol B) :
    ∃ T, Grow.piece B T ∧ frontier B ⊆ T ∧ vol T = v ∧ same B T := by
  have s : frontier B ⊆ B := frontier_subset_closure.trans_eq hc.isClosed.closure_eq
  have a : vol (frontier B) ≤ v := by simpa [vol,z] using hv
  obtain ⟨T,k,i,e⟩ := ProtectedSubset.interval hc hb z isClosed_frontier s a l
  exact ⟨T,k,i,e,boundary_controls hc i k.2.2⟩

/-- A compact enclosure suffices even when B has a boundary of
positive volume. The closure creates no new strict comparisons. -/
def hull (B : Set P) := closure (B ∪ core B)

theorem inside (B : Set P) : B ⊆ hull B := subset_union_left.trans subset_closure

theorem closed_extension (h : keeps B C) : keeps B (closure C) := by
  intro m hm
  have f (u : MatrixPose) : Continuous (applyPose u) :=
    (rot_continuous u.1).add continuous_const
  obtain ⟨a,i,j⟩ := h m hm
  refine ⟨fun g e => ⟨e.1,?_⟩,fun g r e => ?_,fun g r e => ?_⟩
  · exact fun _ k => closure_minimal (fun _ t => (a e).2 _ t)
      (corridor_closed (continuous_const (y:=m)) (f g)) k
  · exact fun _ k => closure_minimal (fun _ t => i g r e _ t) (inlet_closed (f g)) k
  · exact fun _ k => closure_minimal (fun _ t => j g r e _ t)
      (outlet_closed (continuous_const (y:=m)) (f g)) k

theorem hull_keeps (B : Set P) : keeps B (hull B) :=
  closed_extension (fun _ h => inherits h (Subset.refl (B ∪ core B)))

theorem bounded (hc : IsCompact B) : IsCompact (hull B) := by
  obtain ⟨L,b⟩ := hc.exists_bound_of_continuousOn continuous_id.continuousOn
  have a (p : P) (hp : p ∈ B) : p ∈ cube L := by
    have h (i) : |p i| ≤ L :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm p i).trans (b p hp))
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  refine (show IsCompact (cube L) from isCompact_Icc).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_Icc)
  rintro p (hp|hp)
  · exact a p hp
  obtain ⟨x,hx,y,hy,u,w⟩ := hp 1 SO.one_mem
  simp only [one_mulVec,below] at u w
  have i := a _ hx
  have j := a _ hy
  constructor
  · intro k
    fin_cases k
    · exact (i.1 0).trans u.1.le
    · exact (j.1 1).trans w.2.1.le
    · exact (i.1 2).trans u.2.2.le
  · intro k
    fin_cases k
    · exact w.1.le.trans (j.2 0)
    · exact u.2.1.le.trans (i.2 1)
    · exact w.2.2.le.trans (j.2 2)

theorem order_trans {a b c : P} (h : below a b) (k : below b c) : below a c :=
  ⟨h.1.trans k.1,k.2.1.trans h.2.1,h.2.2.trans k.2.2⟩

theorem core_sub (h : C ⊆ hull B) : core C ⊆ core B := by
  intro p hp A k
  obtain ⟨x,hx,y,hy,i,j⟩ := hp A k
  obtain ⟨u,l,a⟩ := mem_closure_iff.mp (h hx) _
    (order_open (rot_continuous A) (continuous_const (y:=A *ᵥ p))) i
  obtain ⟨w,r,b⟩ := mem_closure_iff.mp (h hy) _
    (order_open (continuous_const (y:=A *ᵥ p)) (rot_continuous A)) j
  have left : ∃ q ∈ B, below (A *ᵥ q) (A *ᵥ p) := by
    rcases a with e|e
    · exact ⟨u,e,l⟩
    obtain ⟨q,eq,_,_,v,_⟩ := e A k
    exact ⟨q,eq,order_trans v l⟩
  obtain ⟨q,eq,v⟩ := left
  rcases b with e|e
  · exact ⟨q,eq,w,e,v,r⟩
  obtain ⟨_,_,t,et,_,z⟩ := e A k
  exact ⟨q,eq,t,et,v,order_trans r z⟩

theorem complete (hc : IsCompact B) (hb : IsConnected B) :
    ∃ C, IsCompact C ∧ IsConnected C ∧ B ⊆ C ∧ same B C ∧ Saturation.saturated C := by
  obtain ⟨p,hp⟩ := hb.nonempty
  let C := connectedComponentIn (hull B) p
  have i : B ⊆ C := hb.2.subset_connectedComponentIn hp (inside B)
  have j : C ⊆ hull B := connectedComponentIn_subset _ _
  have k : IsConnected C := isConnected_connectedComponentIn_iff.mpr (inside B hp)
  have c : IsCompact C :=
    (bounded hc).of_isClosed_subset (closure_subset_iff_isClosed.mp
      (k.2.closure.subset_connectedComponentIn (subset_closure (i hp))
        (closure_minimal j isClosed_closure))) j
  refine ⟨C,c,k,i,⟨compose (hull_keeps B) (restrict j),restrict i⟩,?_⟩
  intro T t u
  have s : T ⊆ hull B := t.2.2.trans
    (union_subset j ((core_sub j).trans (subset_union_right.trans subset_closure)))
  exact Grow.mono (t.2.1.2.subset_connectedComponentIn (u (i hp)) s) c

theorem all_volumes (hc : IsCompact B) (hb : IsConnected B) (hv : 0 ≤ v) (le : v ≤ vol B) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ vol T = v ∧ same B T := by
  obtain ⟨C,c,k,i,h,s⟩ := complete hc hb
  obtain ⟨T,⟨a,b,_⟩,_,e,f⟩ := reduce c k (Saturation.boundary s c k) hv
    (le.trans (Grow.mono i c))
  exact ⟨T,a,b,e,compose h.1 f.1,compose f.2 h.2⟩

#print axioms compose
#print axioms restrict
#print axioms equal
#print axioms ray_hit
#print axioms enclosed
#print axioms boundary_controls
#print axioms reduce
#print axioms inside
#print axioms closed_extension
#print axioms hull_keeps
#print axioms bounded
#print axioms order_trans
#print axioms core_sub
#print axioms complete
#print axioms all_volumes

end
end OrourkeSofa.Remote.PoseClass
