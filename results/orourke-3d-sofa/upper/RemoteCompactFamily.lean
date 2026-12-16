import RemoteTransfer
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Closedness of families of bodies and marked pose continua

Use the Vietoris topology on compact sets. We impose closed conditions
on all material points and poses, and a lower bound on volume. Projection
away from a compact box of witnesses preserves closedness.
-/

namespace OrourkeSofa.Remote.CompactFamily

open Set TopologicalSpace Filter Topology MeasureTheory Limit
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Project away witnesses restricted to a compact set. -/
theorem project_closed {D : Set Y} (cd : IsCompact D) {P : X → Y → Prop}
    (h : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {x | ∃ y ∈ D, P x y} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have miss : {x} ×ˢ D ⊆ {p : X × Y | P p.1 p.2}ᶜ := by
    rintro ⟨_,y⟩ ⟨rfl,hy⟩ hp
    exact hx ⟨y,hy,hp⟩
  obtain ⟨U,V,u,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton cd h.isOpen_compl miss
  filter_upwards [u.mem_nhds (a (mem_singleton x))] with z hz
  rintro ⟨y,hy,hp⟩
  exact c (show (z,y) ∈ U ×ˢ V from ⟨hz,b hy⟩) hp

theorem test_closed {f : X → Compacts Y} (cf : Continuous f) {P : X → Y → Prop}
    (h : IsClosed {p : X × Y | P p.1 p.2}) :
    IsClosed {x | ∀ y ∈ f x, P x y} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  change ¬∀ y ∈ f x, P x y at hx
  push Not at hx
  obtain ⟨y,hy,e⟩ := hx
  obtain ⟨U,V,u,v,a,b,c⟩ := isOpen_prod_iff.mp h.isOpen_compl x y e
  have hit := Compacts.isOpen_inter_nonempty_of_isOpen v
  filter_upwards [u.mem_nhds a,(hit.preimage cf).mem_nhds (show ((f x : Set Y) ∩ V).Nonempty
      from ⟨y,hy,b⟩)] with z hz h'
  obtain ⟨w,hw,l⟩ := h'
  intro p
  exact c (show (z,w) ∈ U ×ˢ V from ⟨hz,l⟩) (p w hw)

theorem preconnected_closed [T2Space Y] :
    IsClosed {K : Compacts Y | IsPreconnected (K : Set Y)} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro K h
  change ¬IsPreconnected (K : Set Y) at h
  unfold IsPreconnected at h
  simp only [not_forall] at h
  obtain ⟨A,B,a,b,c,⟨p,hp,pa⟩,⟨q,hq,qb⟩,miss⟩ := h
  have sep : Disjoint ((K : Set Y) \ B) ((K : Set Y) \ A) :=
    disjoint_left.mpr fun z hz ht => (c hz.1).elim ht.2 hz.2
  have apart : ((K : Set Y) \ B) ×ˢ ((K : Set Y) \ A) ⊆ {p : Y × Y | p.1 = p.2}ᶜ := by
    rintro ⟨x,y⟩ ⟨m,n⟩ e
    change x = y at e
    exact disjoint_left.mp sep m (e ▸ n)
  obtain ⟨U,V,u,v,i,j,d⟩ := generalized_tube_lemma
    (K.isCompact.inter_right b.isClosed_compl) (K.isCompact.inter_right a.isClosed_compl)
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl apart
  have sub : (K : Set Y) ⊆ U ∪ V := by
    intro z hz
    by_cases t : z ∈ B
    · exact Or.inr (j ⟨hz,fun l => miss ⟨z,hz,l,t⟩⟩)
    · exact Or.inl (i ⟨hz,t⟩)
  have s : ((K : Set Y) ∩ U).Nonempty := ⟨p,hp,i ⟨hp,fun l => miss ⟨p,hp,pa,l⟩⟩⟩
  have t : ((K : Set Y) ∩ V).Nonempty := ⟨q,hq,j ⟨hq,fun l => miss ⟨q,hq,l,qb⟩⟩⟩
  filter_upwards [(Compacts.isOpen_subsets_of_isOpen (u.union v)).mem_nhds sub,
    (Compacts.isOpen_inter_nonempty_of_isOpen u).mem_nhds s,
    (Compacts.isOpen_inter_nonempty_of_isOpen v).mem_nhds t] with L r e f
  intro k
  obtain ⟨z,_,zu,zv⟩ := k U V u v r e f
  exact d (show (z,z) ∈ U ×ˢ V from ⟨zu,zv⟩) rfl

theorem connected_closed [T2Space Y] :
    IsClosed {K : Compacts Y | IsConnected (K : Set Y)} := by
  have a : IsClosed {K : Compacts Y | (K : Set Y).Nonempty} := by
    simpa only [inter_univ] using Compacts.isClosed_inter_nonempty_of_isClosed
      (isClosed_univ (X:=Y))
  exact a.inter preconnected_closed

theorem volume_closed {f : X → Compacts P} {v : X → ℝ} (cf : Continuous f)
    (cv : Continuous v) : IsClosed {x | v x ≤ vol (f x)} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  obtain ⟨a,ha,b⟩ := exists_between (not_le.mp (show ¬v x ≤ vol (f x) from hx))
  have pos : 0 ≤ a := ENNReal.toReal_nonneg.trans ha.le
  have small : volume (f x : Set P) < ENNReal.ofReal a := by
    rw [← ENNReal.toReal_lt_toReal (f x).isCompact.measure_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal pos]
    exact ha
  obtain ⟨U,i,u,h⟩ := (f x : Set P).exists_isOpen_lt_of_lt _ small
  filter_upwards [((Compacts.isOpen_subsets_of_isOpen u).preimage cf).mem_nhds i,
    (cv.tendsto x).eventually (lt_mem_nhds b)] with y hy l
  have k := (measure_mono (μ:=volume) (show (f y : Set P) ⊆ U from hy)).trans_lt h
  rw [← ENNReal.toReal_lt_toReal (f y).isCompact.measure_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal pos] at k
  exact (k.trans l).not_ge

theorem rotations : IsCompact {R : Mat | R ∈ SO} := by
  have eq : {R : Mat | R ∈ SO} = matrixOf '' face := by
    ext R
    constructor
    · intro h
      obtain ⟨k,hk⟩ := some_chart R
      exact ⟨_,rep_matrix h hk⟩
    · rintro ⟨q,hq,rfl⟩
      exact matrix_mem hq
  rw [eq]
  exact face_compact.image_of_continuousOn matrix_cont

variable {M v : X → ℝ} {p : X → P} {g t : X → MatrixPose}
    {B : X → Compacts P} {K : X → Compacts MatrixPose}

theorem inlet_closed (hp : Continuous p) : IsClosed {x | inlet (p x)} :=
  (isClosed_le ((continuous_apply 0).comp hp) continuous_const).inter
    ((isClosed_le continuous_const ((continuous_apply 1).comp hp)).inter
      ((isClosed_le ((continuous_apply 1).comp hp) continuous_const).inter
        ((isClosed_le continuous_const ((continuous_apply 2).comp hp)).inter
          (isClosed_le ((continuous_apply 2).comp hp) continuous_const))))

theorem outlet_closed (hm : Continuous M) (hp : Continuous p) :
    IsClosed {x | outlet (M x) (p x)} :=
  (isClosed_le continuous_const ((continuous_apply 0).comp hp)).inter
    ((isClosed_le ((continuous_apply 0).comp hp) continuous_const).inter
      ((isClosed_le (hm.add continuous_const) ((continuous_apply 1).comp hp)).inter
        ((isClosed_le ((continuous_apply 1).comp hp) (hm.add continuous_const)).inter
          (isClosed_le continuous_const ((continuous_apply 2).comp hp)))))

theorem corridor_closed (hm : Continuous M) (hp : Continuous p) :
    IsClosed {x | corridor (M x) (p x)} := by
  have mid : IsClosed {x | middleArm (M x) (p x)} :=
    (isClosed_le continuous_const ((continuous_apply 0).comp hp)).inter
      ((isClosed_le ((continuous_apply 0).comp hp) continuous_const).inter
        ((isClosed_le continuous_const ((continuous_apply 1).comp hp)).inter
          ((isClosed_le ((continuous_apply 1).comp hp) (hm.add continuous_const)).inter
            ((isClosed_le continuous_const ((continuous_apply 2).comp hp)).inter
              (isClosed_le ((continuous_apply 2).comp hp) continuous_const)))))
  exact (inlet_closed hp).union (mid.union (outlet_closed hm hp))

theorem legal_closed (hm : Continuous M) (hb : Continuous B) (hg : Continuous g) :
    IsClosed {x | g x ∈ legal (M x) (B x)} := by
  have h : IsClosed {x | ∀ p ∈ B x, corridor (M x) (applyPose (g x) p)} :=
    test_closed hb (corridor_closed (hm.comp continuous_fst)
      (Opposition.action_cont.comp ((hg.comp continuous_fst).prodMk continuous_snd)))
  exact (rotations.isClosed.preimage hg.fst).inter h

def valid (M v : ℝ) (B : Compacts P) (K : Compacts MatrixPose) (g t : MatrixPose) : Prop :=
  IsConnected (B : Set P) ∧ IsConnected (K : Set MatrixPose) ∧ v ≤ vol B ∧
    g ∈ K ∧ t ∈ K ∧ enters B g ∧ exits M B t ∧ (∀ z ∈ K, z ∈ legal M B)

theorem valid_closed (hm : Continuous M) (hv : Continuous v) (hb : Continuous B)
    (hk : Continuous K) (hg : Continuous g) (ht : Continuous t) :
    IsClosed {x | valid (M x) (v x) (B x) (K x) (g x) (t x)} := by
  have a : IsClosed {x | enters (B x) (g x)} :=
    test_closed hb (inlet_closed
      (Opposition.action_cont.comp ((hg.comp continuous_fst).prodMk continuous_snd)))
  have b : IsClosed {x | exits (M x) (B x) (t x)} :=
    test_closed hb (outlet_closed (hm.comp continuous_fst)
      (Opposition.action_cont.comp ((ht.comp continuous_fst).prodMk continuous_snd)))
  have c : IsClosed {x | ∀ z ∈ K x, z ∈ legal (M x) (B x)} :=
    test_closed hk (legal_closed (hm.comp continuous_fst) (hb.comp continuous_fst) continuous_snd)
  exact (connected_closed.preimage hb).inter ((connected_closed.preimage hk).inter
    ((volume_closed hb hv).inter ((Compacts.isClosed_setOfPred_mem.preimage (hg.prodMk hk)).inter
      ((Compacts.isClosed_setOfPred_mem.preimage (ht.prodMk hk)).inter
        (a.inter (b.inter c))))))

def cube (D : ℝ) : Set P := Icc (fun _ => -D) (fun _ => D)
def boxOf (D : ℝ) : Set MatrixPose := {R : Mat | R ∈ SO} ×ˢ cube D

def records (D : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ B : Compacts P, (B : Set P) ⊆ cube D ∧
    ∃ K : Compacts MatrixPose, (K : Set MatrixPose) ⊆ boxOf D ∧
    ∃ g ∈ boxOf D, ∃ t ∈ boxOf D, valid p.1 p.2 B K g t}

theorem records_closed (D : ℝ) : IsClosed (records D) := by
  have a : IsCompact (cube D) := isCompact_Icc
  have b : IsCompact (boxOf D) := rotations.prod a
  unfold records
  refine project_closed (Compacts.isCompact_subsets_of_isCompact a) ?_
  refine project_closed (Compacts.isCompact_subsets_of_isCompact b) ?_
  refine project_closed b ?_
  refine project_closed b ?_
  exact valid_closed continuous_fst.fst.fst.fst.fst continuous_fst.fst.fst.fst.snd
    continuous_fst.fst.fst.snd continuous_fst.fst.snd continuous_fst.snd continuous_snd

theorem read_record {m v D : ℝ} (h : (m,v) ∈ records D) :
    ∃ w ∈ relaxedVolumes m, v ≤ w := by
  obtain ⟨B,_,K,_,g,_,t,_,hb,hk,r,hg,ht,a,b,sub⟩ := h
  exact ⟨_,⟨_,B.isCompact,hb,⟨g,t,a,b,K,K.isCompact,hk,fun _ => sub _,hg,ht⟩,rfl⟩,r⟩

#print axioms project_closed
#print axioms test_closed
#print axioms preconnected_closed
#print axioms connected_closed
#print axioms volume_closed
#print axioms rotations
#print axioms inlet_closed
#print axioms outlet_closed
#print axioms corridor_closed
#print axioms legal_closed
#print axioms valid_closed
#print axioms records_closed
#print axioms read_record

end
end OrourkeSofa.Remote.CompactFamily
