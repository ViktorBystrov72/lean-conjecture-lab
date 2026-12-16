import RemoteGrow

/-!
# A single material box at all positive clear lengths

Keep the existing material grid on [0,6] × [0,1]². Physical points
are twice the coordinates of that grid. The entrance frame can be
fixed at the identity even for compact connected pose traces.
-/

namespace OrourkeSofa.Remote.UniversalBox

open Set Matrix Limit Transfer Distant
noncomputable section

variable {M : ℝ} {B : Set P} {g t : MatrixPose}

theorem diameter (hm : 0 < M) (hb : IsConnected B) (pass : physicalContinuum M B) :
    diameterSqLE B 81 := by
  intro p hp q hq
  rcases lt_or_ge 41 (4*M^2) with e|e
  · exact (Compression.connected_diameter hb hm e pass p hp q hq).trans (by norm_num)
  have b : M < 13/4 := by nlinarith
  have r := crude_connected hb hm pass p hp q hq
  linarith only [r,e,b]

def fixed (M : ℝ) (B : Set P) : Prop :=
  ∃ g t, g.1 = (1 : Mat) ∧ enters B g ∧ exits M B t ∧ Spans (legal M B) g t

theorem turn (en : enters B g) (ex : exits M B t) (path : Spans (legal M B) g t) :
    fixed M (rotated g.1 B) := by
  have hr := path.left.1
  refine ⟨align g.1 g,align g.1 t,right_rot hr,?_,?_,path.map (align_cont g.1).continuousOn ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact en x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact ex x hx
  · intro v hv
    refine ⟨SO.mul_mem hv.1 (transpose_mem hr),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact hv.2 x hx

theorem center (h : fixed M B) (p : P) : fixed M (recenter B p) := by
  obtain ⟨g,t,e,en,ex,path⟩ := h
  refine ⟨Clamp.anchor p g,Clamp.anchor p t,e,?_,?_,path.map (Clamp.anchor_cont p).continuousOn ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [Clamp.anchor_point]
    exact en x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [Clamp.anchor_point]
    exact ex x hx
  · intro v hv
    refine ⟨hv.1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [Clamp.anchor_point]
    exact hv.2 x hx

theorem span (hm : 0 < M) (hb : IsConnected B) (f : fixed M B)
    {p q : P} (hp : p ∈ B) (hq : q ∈ B) (i : Fin 3) :
    p i-q i ≤ (if i = 0 then 9 else 1 : ℝ) := by
  obtain ⟨g,t,e,en,ex,path⟩ := f
  obtain ⟨_,p₀,p₁,p₂,p₃⟩ := en p hp
  obtain ⟨_,q₀,q₁,q₂,q₃⟩ := en q hq
  simp only [applyPose,e,one_mulVec,Pi.add_apply] at *
  fin_cases i <;> norm_num
  · have d := diameter hm hb ⟨g,t,en,ex,path⟩ q hq p hp
    rw [sqDist] at d
    nlinarith only [d,sq_nonneg (p 1-q 1),sq_nonneg (p 2-q 2),sq_nonneg (p 0-q 0-9)]
  · linarith
  · linarith

theorem inside (hm : 0 < M) (hc : IsCompact B) (hb : IsConnected B) (f : fixed M B) :
    copyAt (1/2) (recenter B (supportMin B)) ⊆ box := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  apply (in_box _).mpr
  intro i
  obtain ⟨q,hq⟩ := attained_min hc hb.nonempty north i
  rw [north_rot] at hq
  have lo := (bounds hc hp north i).1
  rw [north_rot] at lo
  have hi := span hm hb f hp q.property i
  change 0 ≤ 1/2 * (p i-minimum B north i) ∧ 1/2 * (p i-minimum B north i) ≤ _
  rw [← hq]
  refine ⟨by linarith,?_⟩
  fin_cases i <;> norm_num [side] at hi ⊢ <;> linarith

theorem normalize (hm : 0 < M) {v : ℝ} (hv : v ∈ relaxedVolumes M) :
    ∃ C, C ⊆ box ∧ IsCompact C ∧ IsConnected C ∧ fixed M (copyAt 2 C) ∧ 8*vol C = v := by
  obtain ⟨B,hc,hb,⟨g,t,en,ex,path⟩,rfl⟩ := hv
  let D := rotated g.1 B
  let E := recenter D (supportMin D)
  have f := turn en ex path
  have c : IsCompact D := hc.image (rot_continuous g.1)
  have b : IsConnected D := hb.image _ (rot_continuous g.1).continuousOn
  have k : IsCompact E := recenter_compact c _
  have l : IsConnected E := recenter_connected b _
  refine ⟨copyAt (1/2) E,inside hm c b f,copy_compact k _,copy_connected l _,?_,?_⟩
  · rw [twice_scaled E 1 (show (0:ℝ) < 2 by norm_num)]
    simpa [copyAt] using center f (supportMin D)
  · rw [copy_volume k (show (0:ℝ) < 1/2 by norm_num)]
    unfold E D
    rw [recenter_vol,rotated_volume path.left.1 hc]
    ring

#print axioms diameter
#print axioms turn
#print axioms center
#print axioms span
#print axioms inside
#print axioms normalize

end
end OrourkeSofa.Remote.UniversalBox
