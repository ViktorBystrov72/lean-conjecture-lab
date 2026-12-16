import RemoteCompression
import RemotePoseLift

/-!
# Lengthening a corridor without simultaneous protrusions

A closed cover by the two full slabs suffices for a connected trace
of poses. At a switch all intermediate vertical translations are
allowed. This includes the case of diameter exactly equal to the gap.
-/

namespace OrourkeSofa.Remote.ClosedTransfer

open Set Matrix Limit Transfer Compression Distant
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compactness lets us test connectedness on the base and the fibers. -/
theorem graph [T2Space X] {K : Set X} {G : Set (X × Y)}
    (compact : IsCompact G) (conn : IsPreconnected K)
    (base : ∀ x y, (x,y) ∈ G → x ∈ K)
    (onto : ∀ x ∈ K, ∃ y, (x,y) ∈ G)
    (fibers : ∀ x ∈ K, IsPreconnected {y | (x,y) ∈ G}) : IsPreconnected G := by
  apply isPreconnected_closed_iff.mpr
  rintro A B ca cb sub ⟨⟨a,y⟩,ha,ya⟩ ⟨⟨b,z⟩,hb,zb⟩
  have p : K ⊆ Prod.fst '' (G ∩ A) ∪ Prod.fst '' (G ∩ B) := by
    intro x hx
    obtain ⟨t,ht⟩ := onto x hx
    rcases sub ht with j|j
    · exact Or.inl ⟨(x,t),⟨ht,j⟩,rfl⟩
    · exact Or.inr ⟨(x,t),⟨ht,j⟩,rfl⟩
  obtain ⟨x,hx,⟨⟨s,v⟩,⟨hv,hA⟩,ep⟩,⟨⟨r,w⟩,⟨hw,hB⟩,eq⟩⟩ :=
    isPreconnected_closed_iff.mp conn _ _
      ((compact.inter_right ca).image continuous_fst).isClosed
      ((compact.inter_right cb).image continuous_fst).isClosed p
      ⟨a,base a y ha,(a,y),⟨ha,ya⟩,rfl⟩ ⟨b,base b z hb,(b,z),⟨hb,zb⟩,rfl⟩
  change s = x at ep
  change r = x at eq
  subst s r
  have c : Continuous (fun y : Y => (x,y)) := continuous_const.prodMk continuous_id
  obtain ⟨u,hu,hu₁,hu₂⟩ := isPreconnected_closed_iff.mp (fibers x hx)
    _ _ (ca.preimage c) (cb.preimage c) (fun _ h => sub h) ⟨v,hv,hA⟩ ⟨w,hw,hB⟩
  exact ⟨(x,u),hu,hu₁,hu₂⟩

def bridge (K A B : Set X) (d : ℝ) : Set (X × ℝ) :=
  (K ×ˢ Icc (0:ℝ) d) ∩
    ((Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' {d}) ∩ (Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' {0}))

theorem bridge_compact {K A B : Set X} (k : IsCompact K) (a : IsClosed A) (b : IsClosed B)
    (d : ℝ) : IsCompact (bridge K A B d) :=
  (k.prod isCompact_Icc).inter_right
    (((a.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)).inter
      ((b.preimage continuous_fst).union (isClosed_singleton.preimage continuous_snd)))

theorem bridge_connected [T2Space X] {K A B : Set X} {d : ℝ}
    (k : IsCompact K) (c : IsPreconnected K) (a : IsClosed A) (b : IsClosed B)
    (split : K ⊆ A ∪ B) (hd : 0 ≤ d) : IsPreconnected (bridge K A B d) := by
  refine graph (bridge_compact k a b _) c (fun _ _ h => h.1.1) ?_ ?_
  · intro x hx
    rcases split hx with h|h
    · exact ⟨0,⟨hx,le_rfl,hd⟩,Or.inl h,Or.inr rfl⟩
    · exact ⟨d,⟨hx,hd,le_rfl⟩,Or.inr rfl,Or.inl h⟩
  · intro x hx
    refine Set.OrdConnected.isPreconnected ?_
    constructor
    intro t ht u hu v hv
    refine ⟨⟨hx,ht.1.2.1.trans hv.1,hv.2.trans hu.1.2.2⟩,?_,?_⟩
    · rcases ht.2.1 with h|h
      · exact Or.inl h
      · change t = d at h
        exact Or.inr (le_antisymm (hv.2.trans hu.1.2.2) (h ▸ hv.1))
    · rcases hu.2.2 with h|h
      · exact Or.inl h
      · change u = 0 at h
        exact Or.inr (le_antisymm (h ▸ hv.2) (ht.1.2.1.trans hv.1))

variable {M N : ℝ} {B : Set P} {g t : MatrixPose}

def lower (B : Set P) : Set MatrixPose := {g | ∀ p ∈ B, applyPose g p 2 ≤ 1}
def upper (B : Set P) : Set MatrixPose := {g | ∀ p ∈ B, 0 ≤ applyPose g p 0}

theorem projected (p : P) (i : Fin 3) : Continuous (fun g => applyPose g p i) :=
  (continuous_apply i).comp (Opposition.action_cont.comp (continuous_id.prodMk continuous_const))

theorem lower_closed (B : Set P) : IsClosed (lower B) := by
  simp only [lower,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (projected p _) continuous_const

theorem upper_closed (B : Set P) : IsClosed (upper B) := by
  simp only [upper,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le continuous_const (projected p _)

theorem split_slabs (hm : 0 < M) (hd : diameterSqLE B (M^2)) :
    legal M B ⊆ lower B ∪ upper B := by
  intro g hg
  by_contra h
  simp only [mem_union,lower,upper,mem_ofPred_eq,not_or] at h
  push Not at h
  obtain ⟨⟨p,hp,z⟩,⟨q,hq,x⟩⟩ := h
  have u := (walls hm _).mp (hg.2 p hp)
  have v := (walls hm _).mp (hg.2 q hq)
  have y := u.2.2.2.2.2.resolve_right z.not_ge
  have j := v.2.2.2.2.1.resolve_left x.not_ge
  have xp : 0 ≤ applyPose g p 0 := u.2.2.2.2.1.resolve_right (by linarith)
  have span : M^2 ≤ (applyPose g p 1-applyPose g q 1)^2 := by gcongr; linarith
  have big := hd q hq p hp
  rw [← rigid_pose hg.1,sqDist] at big
  linarith only [big,span,sq_pos_of_pos (sub_pos.mpr (x.trans_le xp)),
    sq_nonneg (applyPose g p 2-applyPose g q 2)]

def raise (z : MatrixPose × ℝ) : MatrixPose :=
  (z.1.1, z.1.2 + ![0,z.2,0])

theorem raise_cont : Continuous raise := by
  refine continuous_fst.fst.prodMk (continuous_fst.snd.add (continuous_pi ?_))
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_snd
  · exact continuous_const

theorem identity (g : MatrixPose) : raise (g,0) = g := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [raise] <;> rfl

theorem correct (hm : 0 < M) (long : M ≤ N) (hg : g ∈ legal M B)
    {s : ℝ} (hs : s ∈ Icc 0 (N-M))
    (lo : g ∈ lower B ∨ s = N-M) (up : g ∈ upper B ∨ s = 0) :
    raise (g,s) ∈ legal N B := by
  refine ⟨hg.1,fun p hp => (walls (hm.trans_le long) _).mpr ?_⟩
  obtain ⟨x,y,u,z,e,f⟩ := (walls hm _).mp (hg.2 p hp)
  have eq : applyPose (raise (g,s)) p = applyPose g p + ![0,s,0] := by
    simp only [raise,applyPose,add_assoc]
  rw [eq]
  change Translation.Fits N (applyPose g p 0+0) (applyPose g p 1+s) (applyPose g p 2+0)
  rw [add_zero,add_zero]
  refine ⟨x,add_nonneg y hs.1,by linarith [hs.2],z,?_,?_⟩
  · rcases up with h|rfl
    · exact Or.inl (h p hp)
    · simpa using e
  · rcases lo with h|rfl
    · exact Or.inr (h p hp)
    · exact f.imp_left (by intro; linarith)

theorem raise_exit (N : ℝ) (exit : exits M B t) :
    exits N B (raise (t,N-M)) := by
  intro p hp
  obtain ⟨a,b,c,d,e⟩ := exit p hp
  have eq : applyPose (raise (t,N-M)) p = applyPose t p + ![0,N-M,0] := by
    simp only [raise,applyPose,add_assoc]
  rw [eq]
  exact ⟨by simpa using a,by simpa using b,by change N+1 ≤ applyPose t p 1+(N-M); linarith,
    by change applyPose t p 1+(N-M) ≤ N+2; linarith,by simpa using e⟩

theorem lengthen (hm : 0 < M) (long : M ≤ N)
    {K : Set MatrixPose} (c : IsCompact K) (k : IsConnected K)
    (sub : K ⊆ legal M B) (split : K ⊆ lower B ∪ upper B)
    (a : g ∈ K) (b : t ∈ K) (en : enters B g) (ex : exits M B t) :
    physicalContinuum N B := by
  have d := sub_nonneg.mpr long
  have j := bridge_compact c (lower_closed B) (upper_closed B) (N-M)
  have l := bridge_connected c k.isPreconnected (lower_closed B) (upper_closed B) split d
  have p : (g,0) ∈ bridge K (lower B) (upper B) (N-M) :=
    ⟨⟨a,le_rfl,d⟩,Or.inl (fun _ h => (en _ h).2.2.2.2),Or.inr rfl⟩
  have q : (t,N-M) ∈ bridge K (lower B) (upper B) (N-M) :=
    ⟨⟨b,d,le_rfl⟩,Or.inr rfl,Or.inl (fun _ h => (ex _ h).1)⟩
  refine ⟨g,_,en,raise_exit N ex,_,j.image raise_cont,
    (show IsConnected _ from ⟨⟨_,p⟩,l⟩).image raise raise_cont.continuousOn,?_,
    ⟨_,p,identity g⟩,mem_image_of_mem _ q⟩
  rintro _ ⟨⟨w,s⟩,h,rfl⟩
  exact correct hm long (sub h.1.1) h.1.2 h.2.1 h.2.2

theorem diameter_transfer (hm : 0 < M) (long : M ≤ N) (hd : diameterSqLE B (M^2))
    (pass : physicalContinuum M B) : physicalContinuum N B := by
  obtain ⟨g,t,en,ex,K,c,k,sub,a,b⟩ := pass
  exact lengthen hm long c k sub (sub.trans (split_slabs hm hd)) a b en ex

theorem source_bound (m : Real.sqrt 33 ≤ M) (hb : IsConnected B)
    (pass : physicalContinuum M B) : diameterSqLE B (M^2) := by
  obtain ⟨a,b⟩ := room_of_target (N:=M) (by linarith) le_rfl
  have e : 33 ≤ M^2 := by
    simpa only [Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) m 2
  exact fun p hp q hq => (connected_diameter hb a b pass p hp q hq).trans e

theorem distant (m : Real.sqrt 33 ≤ M) (n : Real.sqrt 33-2 ≤ N)
    (hc : IsCompact B) (hb : IsConnected B) (pass : physicalContinuum M B) :
    physicalContinuum N B := by
  rcases le_total N M with h|h
  · exact shorter_connected hc hb n h pass
  · exact diameter_transfer (by linarith [(room_of_target (N:=M) (by linarith) le_rfl).1])
      h (source_bound m hb pass) pass

theorem connected_interval (m : Real.sqrt 33 ≤ M) : relaxedVolumes M = Icc 0 V := by
  rw [show Icc 0 V = relaxedVolumes 6 from (relaxed_interval le_rfl).symm]
  refine Subset.antisymm ?_ (connected_inclusion (by linarith))
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,distant m (by linarith [gap_length (le_refl (6:ℝ))]) hc hb pass,rfl⟩

theorem series (m : Real.sqrt 33 ≤ M) : IsLUB (physicalVolumes M) V := by
  refine ⟨?_,fun _ h => series_lower (by linarith) h⟩
  rintro _ ⟨B,hc,hb,pass,rfl⟩
  have h : vol B ∈ relaxedVolumes M := ⟨B,hc,hb,relax pass,rfl⟩
  rw [connected_interval m] at h
  exact h.2

#print axioms graph
#print axioms bridge_compact
#print axioms bridge_connected
#print axioms projected
#print axioms lower_closed
#print axioms upper_closed
#print axioms split_slabs
#print axioms raise_cont
#print axioms identity
#print axioms correct
#print axioms raise_exit
#print axioms lengthen
#print axioms diameter_transfer
#print axioms source_bound
#print axioms distant
#print axioms connected_interval
#print axioms series

end
end OrourkeSofa.Remote.ClosedTransfer
