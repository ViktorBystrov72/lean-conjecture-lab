import RemoteCompactFamily

/-!
# Uniform bounds on witnesses for a bounded range of clear lengths

Translate one material point to the origin and clip the two unbounded
translation coordinates in the outer arms. This preserves legal poses
and the endpoint tests, including at a zero face coordinate.
-/

namespace OrourkeSofa.Remote.Clamp

open Set Matrix TopologicalSpace Transfer Limit CompactFamily
noncomputable section

variable {B : Set P} {p a : P} {g : MatrixPose} {D M U : ℝ}

def anchor (a : P) (g : MatrixPose) : MatrixPose := (g.1,applyPose g a)

theorem anchor_cont (a : P) : Continuous (anchor a) :=
  continuous_fst.prodMk (Opposition.action_cont.comp (continuous_id.prodMk continuous_const))

theorem anchor_point (a p : P) (g : MatrixPose) :
    applyPose (anchor a g) (p-a) = applyPose g p := by
  simp only [anchor,applyPose,mulVec_sub,← add_assoc,sub_add_cancel]

theorem recentered (pass : travels M B) (a : P) : travels M (recenter B a) := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  refine ⟨anchor a g,anchor a t,?_,?_,(path.map (anchor_cont a).continuousOn).mono ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [anchor_point]
    exact en p hp
  · rintro _ ⟨p,hp,rfl⟩
    rw [anchor_point]
    exact ex p hp
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨hv.1,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [anchor_point]
    exact hv.2 p hp

theorem component_bound (d : 0 ≤ D) (h : sqDist 0 p ≤ D^2) (i : Fin 3) :
    |p i| ≤ D := by
  rw [sqDist] at h
  simp only [Pi.zero_apply,sub_zero] at h
  have b : (p i)^2 ≤ D^2 := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk] <;>
      linarith only [h,sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 2)]
  nlinarith only [b,sq_abs (p i),abs_nonneg (p i),d]

theorem rotated_bound (d : 0 ≤ D) (h : sqDist 0 p ≤ D^2) (hg : g.1 ∈ SO)
    (i : Fin 3) : |(g.1 *ᵥ p) i| ≤ D := by
  apply component_bound d
  simpa only [mulVec_zero] using (rotation_rigid hg 0 p).le.trans h

def clip (D : ℝ) (g : MatrixPose) : MatrixPose :=
  (g.1,![max (-D) (g.2 0),g.2 1,min (D+1) (g.2 2)])

theorem clip_cont (D : ℝ) : Continuous (clip D) := by
  refine continuous_fst.prodMk (continuous_pi ?_)
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem clip_point (d : 0 ≤ D) (h : sqDist 0 p ≤ D^2) (hg : g.1 ∈ SO) :
    applyPose g p 0 ≤ applyPose (clip D g) p 0 ∧
    (applyPose (clip D g) p 0 ≤ 0 ∨ applyPose (clip D g) p 0 = applyPose g p 0) ∧
    applyPose (clip D g) p 1 = applyPose g p 1 ∧
    applyPose (clip D g) p 2 ≤ applyPose g p 2 ∧
    (1 ≤ applyPose (clip D g) p 2 ∨ applyPose (clip D g) p 2 = applyPose g p 2) := by
  have x := (abs_le.mp (rotated_bound d h hg 0)).2
  have z := (abs_le.mp (rotated_bound d h hg 2)).1
  have e₀ : applyPose (clip D g) p 0 = (g.1 *ᵥ p) 0 + max (-D) (g.2 0) := rfl
  have e₂ : applyPose (clip D g) p 2 = (g.1 *ᵥ p) 2 + min (D+1) (g.2 2) := rfl
  rw [e₀,e₂]
  refine ⟨add_le_add le_rfl (le_max_right _ _),?_,rfl,
    add_le_add le_rfl (min_le_right _ _),?_⟩
  · rcases le_total (-D) (g.2 0) with h|h
    · exact Or.inr (by rw [max_eq_right h]; rfl)
    · exact Or.inl (by rw [max_eq_left h]; linarith)
  · rcases le_total (D+1) (g.2 2) with h|h
    · exact Or.inl (by rw [min_eq_left h]; linarith)
    · exact Or.inr (by rw [min_eq_right h]; rfl)

theorem preserves (d : 0 ≤ D) (h : sqDist 0 p ≤ D^2) (hg : g.1 ∈ SO) :
    (inlet (applyPose g p) → inlet (applyPose (clip D g) p)) ∧
    (outlet M (applyPose g p) → outlet M (applyPose (clip D g) p)) ∧
    (corridor M (applyPose g p) → corridor M (applyPose (clip D g) p)) := by
  obtain ⟨x,a,y,z,b⟩ := clip_point d h hg
  have down : ∀ s : ℝ, 0 ≤ s → applyPose g p 0 ≤ s → applyPose (clip D g) p 0 ≤ s :=
    fun _ hs ht => a.elim (fun h => h.trans hs) (fun e => e.le.trans ht)
  have above : 0 ≤ applyPose g p 2 → 0 ≤ applyPose (clip D g) p 2 :=
    fun h => b.elim (fun u => zero_le_one.trans u) (fun e => h.trans e.ge)
  have en : inlet (applyPose g p) → inlet (applyPose (clip D g) p) := by
    rintro ⟨i,j,k,l,m⟩
    exact ⟨down _ le_rfl i,j.trans y.ge,y.le.trans k,above l,z.trans m⟩
  have ex : outlet M (applyPose g p) → outlet M (applyPose (clip D g) p) := by
    rintro ⟨i,j,k,l,m⟩
    exact ⟨i.trans x,down _ zero_le_one j,k.trans y.ge,y.le.trans l,above m⟩
  refine ⟨en,ex,?_⟩
  rintro (u|⟨i,j,k,l,m,n⟩|v)
  · exact Or.inl (en u)
  · exact Or.inr (Or.inl ⟨i.trans x,down _ zero_le_one j,k.trans y.ge,y.le.trans l,above m,z.trans n⟩)
  · exact Or.inr (Or.inr (ex v))

theorem boxed (hm : 0 < M) (d : M+2 ≤ D) (a : (0:P) ∈ B)
    (hg : g ∈ legal M B) : clip D g ∈ boxOf (D+1) := by
  have h := (walls hm _).mp (hg.2 _ a)
  rw [applyPose,mulVec_zero,zero_add] at h
  obtain ⟨x,y,w,z,_⟩ := h
  refine ⟨hg.1,?_,?_⟩
  · intro i
    fin_cases i
    · exact le_trans (by linarith : -(D+1) ≤ -D) (le_max_left _ _)
    · exact le_trans (by linarith : -(D+1) ≤ 0) y
    · exact le_min (by linarith) (by linarith : -(D+1) ≤ g.2 2)
  · intro i
    fin_cases i
    · exact max_le (by linarith) (by linarith : g.2 0 ≤ D+1)
    · exact w.trans (by linarith)
    · exact min_le_left _ _

theorem record_of_centered (hm : 0 < M) (d : M+2 ≤ D) (hc : IsCompact B)
    (hb : IsConnected B) (a : (0:P) ∈ B) (b : ∀ p ∈ B, sqDist 0 p ≤ D^2)
    (pass : travels M B) : (M,vol B) ∈ records (D+1) := by
  have pos : 0 ≤ D := by linarith
  have sub : B ⊆ cube (D+1) := by
    intro p hp
    constructor <;> intro i <;>
      linarith [(abs_le.mp (component_bound pos (b p hp) i)).1,
        (abs_le.mp (component_bound pos (b p hp) i)).2]
  obtain ⟨g,t,en,ex,path⟩ := pass
  obtain ⟨K,ck,lk,inc,i,j⟩ := Spans.of_path path
  have cg := clip_cont D
  have cut : clip D '' K ⊆ boxOf (D+1) := by
    rintro _ ⟨u,hu,rfl⟩
    exact boxed hm d a (inc hu)
  refine ⟨⟨_,hc⟩,sub,⟨_,ck.image cg⟩,cut,_,boxed hm d a (inc i),_,boxed hm d a (inc j),
    hb,lk.image _ cg.continuousOn,le_rfl,mem_image_of_mem _ i,mem_image_of_mem _ j,?_,?_,?_⟩
  · exact fun p hp => (preserves (M:=M) pos (b p hp) (inc i).1).1 (en p hp)
  · exact fun p hp => (preserves pos (b p hp) (inc j).1).2.1 (ex p hp)
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨(inc hu).1,fun p hp => (preserves pos (b p hp) (inc hu).1).2.2 ((inc hu).2 p hp)⟩

theorem record {v : ℝ} (hm : 0 < M) (up : M ≤ U) (h : v ∈ physicalVolumes M) :
    (M,v) ∈ records (U+9+1) := by
  obtain ⟨B,hc,hb,pass,rfl⟩ := h
  obtain ⟨a,ha⟩ := hb.nonempty
  rw [← recenter_vol B a]
  have p := recentered pass a
  have k := recenter_connected hb a
  have e : (0:P) ∈ recenter B a := ⟨a,ha,sub_self a⟩
  refine record_of_centered hm (by linarith) (recenter_compact hc a) k e ?_ p
  intro x hx
  have d : (M+2)^2 ≤ (U+2)^2 := by gcongr
  exact (crude_diameter k hm p 0 e x hx).trans (by linarith)

#print axioms anchor_cont
#print axioms anchor_point
#print axioms recentered
#print axioms component_bound
#print axioms rotated_bound
#print axioms clip_cont
#print axioms clip_point
#print axioms preserves
#print axioms boxed
#print axioms record_of_centered
#print axioms record

end
end OrourkeSofa.Remote.Clamp
