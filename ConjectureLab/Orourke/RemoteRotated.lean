module

public import ConjectureLab.Orourke.RemotePhysical

/-!
# Removing the initial frame and strengthening the exit

A change of initial frame has determinant one and preserves Lebesgue
volume. After a weak exit, a unit slide in the z direction clears the
last corner with the final rotation unchanged.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix MeasureTheory

noncomputable section

def rotated (R : Mat) (B : Set P) := (fun p => R *ᵥ p) '' B
def align (R : Mat) (g : MatrixPose) : MatrixPose := (g.1 * Rᵀ,g.2)

variable {M : ℝ} {B : Set P} {R : Mat} {g t : MatrixPose}

lemma right_rot (hR : R ∈ SO) : R * Rᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp hR).1

lemma left_rot (hR : R ∈ SO) : Rᵀ * R = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hR).1

lemma transpose_mem (hR : R ∈ SO) : Rᵀ ∈ SO := by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff,transpose_transpose,
    det_transpose]
  exact ⟨left_rot hR,(mem_specialOrthogonalGroup_iff.mp hR).2⟩

lemma rot_continuous (R : Mat) : Continuous (fun p : P => R *ᵥ p) :=
  continuous_const.matrix_mulVec continuous_id

lemma rotation_preserves (hR : R ∈ SO) : MeasurePreserving (toLin' R) := by
  have hd := (mem_specialOrthogonalGroup_iff.mp hR).2
  refine ⟨(toLin' R).continuous_of_finiteDimensional.measurable,?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num)]
  simp [hd]

lemma rotated_volume (hR : R ∈ SO) (hc : IsCompact B) : vol (rotated R B) = vol B := by
  have e : rotated R B = (toLin' Rᵀ) ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_preimage,toLin'_apply,mulVec_mulVec,left_rot hR,one_mulVec]
    · intro hp
      refine ⟨toLin' Rᵀ p,hp,?_⟩
      change R *ᵥ Rᵀ *ᵥ p = p
      rw [mulVec_mulVec,right_rot hR,one_mulVec]
  rw [vol,vol,e,(rotation_preserves (transpose_mem hR)).measure_preimage
    hc.measurableSet.nullMeasurableSet]

lemma align_cont (R : Mat) : Continuous (align R) :=
  (continuous_fst.matrix_mul continuous_const).prodMk continuous_snd

lemma align_point (hR : R ∈ SO) (v : MatrixPose) (p : P) :
    applyPose (align R v) (R *ᵥ p) = applyPose v p := by
  change (v.1 * Rᵀ) *ᵥ R *ᵥ p + v.2 = _
  rw [mulVec_mulVec,Matrix.mul_assoc,left_rot hR,mul_one]
  rfl

lemma initial_matrix (hw : JoinedIn (legal M B) g t) : g.1 ∈ SO :=
  (show g ∈ legal M B by simpa using hw.somePath_mem 0).1

theorem rotate_to_entry (hM : 6 ≤ M) (ha : enters B g) (hz : exits M B t)
    (hw : JoinedIn (legal M B) g t) : moves M (rotated g.1 B) := by
  have hr := initial_matrix hw
  refine from_identity hM (g:=align g.1 g) (t:=align g.1 t) (right_rot hr) ?_ ?_
    ((hw.map (align_cont g.1).continuousOn).mono ?_)
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact ha x hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact hz x hx
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨SO.mul_mem hv.1 (transpose_mem hr),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [align_point hr]
    exact hv.2 x hx

theorem allowed_rotated (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (ha : enters B g) (hz : exits M B t) (hw : JoinedIn (legal M B) g t) :
    allowed M (rotated g.1 B) :=
  ⟨hc.image (rot_continuous _),hb.image _ (rot_continuous _).continuousOn,
    rotate_to_entry hM ha hz hw⟩

def slide (t : MatrixPose) (s : ℝ) : MatrixPose :=
  (t.1,![t.2 0,t.2 1,t.2 2+s])

lemma slide_cont (t : MatrixPose) : Continuous (slide t) := by
  refine continuous_const.prodMk (continuous_pi ?_)
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.add continuous_id

lemma slide_zero (t : MatrixPose) : slide t 0 = t := by
  refine Prod.ext rfl ?_
  funext i
  fin_cases i <;> simp [slide]

lemma slide_z (t : MatrixPose) (s : ℝ) (p : P) :
    applyPose (slide t s) p 2 = applyPose t p 2 + s := by
  change (t.1 *ᵥ p) 2 + (t.2 2 + s) = ((t.1 *ᵥ p) 2 + t.2 2) + s
  ring

lemma slide_exit (hz : exits M B t) {s : ℝ} (hs : 0 ≤ s) : exits M B (slide t s) := by
  intro p hp
  obtain ⟨x,y,z,w,l⟩ := hz p hp
  exact ⟨x,y,z,w,by rw [slide_z]; exact add_nonneg l hs⟩

theorem travels.strong (h : travels M B) : travelsStrong M B := by
  obtain ⟨g,t,ha,hz,hw⟩ := h
  have ht : t ∈ legal M B := by simpa using hw.somePath_mem 1
  refine ⟨g,slide t 1,ha,slide_exit hz zero_le_one,?_,hw.trans ?_⟩
  · intro p hp
    rw [slide_z]
    exact le_add_of_nonneg_left (hz p hp).2.2.2.2
  · refine JoinedIn.ofLine (slide_cont t).continuousOn (slide_zero t) rfl ?_
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨ht.1,fun p hp => Or.inr (Or.inr (slide_exit hz hs.1 p hp))⟩

end
end OrourkeSofa.Remote
