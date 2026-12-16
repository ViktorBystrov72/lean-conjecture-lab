module

public import ConjectureLab.Orourke.RemoteTheorem
public import ConjectureLab.Orourke.RemoteLift

/-!
# The physical problem with arbitrary initial and final rotations

A placement is a proper rotation matrix and a translation. Every point
of the body has to belong to the closed union of the entrance, connecting
arm and exit. The end conditions allow the entire free terminal frame.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix MeasureTheory

noncomputable section

def inlet (p : P) : Prop :=
  p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1

def middleArm (M : ℝ) (p : P) : Prop :=
  0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ M+2 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1

def outlet (M : ℝ) (p : P) : Prop :=
  0 ≤ p 0 ∧ p 0 ≤ 1 ∧ M+1 ≤ p 1 ∧ p 1 ≤ M+2 ∧ 0 ≤ p 2

def corridor (M : ℝ) (p : P) : Prop := inlet p ∨ middleArm M p ∨ outlet M p

def applyPose (g : MatrixPose) (p : P) : P := g.1 *ᵥ p + g.2

def legal (M : ℝ) (B : Set P) : Set MatrixPose :=
  {g | g.1 ∈ SO ∧ ∀ p ∈ B, corridor M (applyPose g p)}

def enters (B : Set P) (g : MatrixPose) : Prop := ∀ p ∈ B, inlet (applyPose g p)

def exits (M : ℝ) (B : Set P) (g : MatrixPose) : Prop :=
  ∀ p ∈ B, outlet M (applyPose g p)

def travels (M : ℝ) (B : Set P) : Prop :=
  ∃ g h, enters B g ∧ exits M B h ∧ JoinedIn (legal M B) g h

def travelsStrong (M : ℝ) (B : Set P) : Prop :=
  ∃ g h, enters B g ∧ exits M B h ∧ (∀ p ∈ B, 1 ≤ applyPose h p 2) ∧
    JoinedIn (legal M B) g h

def physicalVolumes (M : ℝ) : Set ℝ :=
  {v | ∃ B, IsCompact B ∧ IsConnected B ∧ travels M B ∧ vol B = v}

def physicalStrongVolumes (M : ℝ) : Set ℝ :=
  {v | ∃ B, IsCompact B ∧ IsConnected B ∧ travelsStrong M B ∧ vol B = v}

variable {M : ℝ} {B : Set P}

lemma travelsStrong.weaken (h : travelsStrong M B) : travels M B := by
  obtain ⟨g,t,ha,hz,_,hw⟩ := h
  exact ⟨g,t,ha,hz,hw⟩

lemma corridor_iff_pos (hM : 0 < M) (p : P) :
    corridor M p ↔ Translation.Fits M (p 0) (p 1) (p 2) := by
  constructor
  · rintro (⟨x,y,z,w,l⟩|⟨x,y,z,w,l,m⟩|⟨x,y,z,w,l⟩)
    · exact ⟨by linarith,y,by linarith,w,Or.inr z,Or.inr l⟩
    · exact ⟨y,z,w,l,Or.inl x,Or.inr m⟩
    · exact ⟨y,by linarith,w,l,Or.inl x,Or.inl z⟩
  · rintro ⟨x,y,z,w,l,m⟩
    by_cases hx : 0 ≤ p 0
    · rcases m with a|a
      · exact Or.inr (Or.inr ⟨hx,x,a,z,w⟩)
      · exact Or.inr (Or.inl ⟨hx,x,y,z,w,a⟩)
    · have h := l.resolve_left hx
      exact Or.inl ⟨le_of_not_ge hx,y,h,w,m.resolve_left (by linarith)⟩

lemma corridor_iff (hM : 6 ≤ M) (p : P) :
    corridor M p ↔ Translation.Fits M (p 0) (p 1) (p 2) :=
  corridor_iff_pos (by linarith) p

def project (g : Pose) : MatrixPose := (matrixOf g.1,g.2)

lemma project_apply {g : Pose} (h : g.1 ∈ face) (p : P) : applyPose (project g) p = world g p := by
  change matrixOf g.1 *ᵥ p + g.2 = _
  rw [matrix_action h]
  rfl

lemma project_cont (M : ℝ) (B : Set P) : ContinuousOn project (settings M B) :=
  (matrix_cont.comp (s:=settings M B) continuous_fst.continuousOn (fun _ h => h.1)).prodMk
    continuous_snd.continuousOn

lemma project_legal (hM : 6 ≤ M) : project '' settings M B ⊆ legal M B := by
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨matrix_mem hg.1,?_⟩
  intro p hp
  rw [project_apply hg.1,corridor_iff hM]
  exact hg.2 p hp

lemma project_enter {g : Pose} (hg : g ∈ settings M B) (ha : entry B g) :
    enters B (project g) := by
  intro p hp
  rw [project_apply hg.1]
  obtain ⟨x,y,z⟩ := ha.2 p hp
  exact ⟨x,(hg.2 p hp).2.1,y,(hg.2 p hp).2.2.2.1,z⟩

lemma project_exit {g : Pose} (hg : g ∈ settings M B) (hz : leaves M B g) :
    exits M B (project g) := by
  intro p hp
  rw [project_apply hg.1]
  obtain ⟨x,y⟩ := hz p hp
  exact ⟨x,(hg.2 p hp).1,y,(hg.2 p hp).2.2.1,(hg.2 p hp).2.2.2.1⟩

theorem to_physical (hM : 6 ≤ M) (h : moves M B) : travels M B := by
  obtain ⟨g,t,ha,hz,hw⟩ := h
  have hg : g ∈ settings M B := by simpa using hw.somePath_mem 0
  have ht : t ∈ settings M B := by simpa using hw.somePath_mem 1
  exact ⟨_,_,project_enter hg ha,project_exit ht hz,
    (hw.map (project_cont M B)).mono (project_legal hM)⟩

theorem to_physical_strong (hM : 6 ≤ M) (h : clears M B) : travelsStrong M B := by
  obtain ⟨g,t,ha,hz,hs,hw⟩ := h
  have hg : g ∈ settings M B := by simpa using hw.somePath_mem 0
  have ht : t ∈ settings M B := by simpa using hw.somePath_mem 1
  refine ⟨_,_,project_enter hg ha,project_exit ht hz,?_,
    (hw.map (project_cont M B)).mono (project_legal hM)⟩
  intro p hp
  rw [project_apply ht.1]
  exact hs p hp

lemma world_rep {q : Q} (hq : q ∈ face) {g : MatrixPose} (he : matrixOf q = g.1) (p : P) :
    world (q,g.2) p = applyPose g p := by
  change rot q p + g.2 = g.1 *ᵥ p + g.2
  rw [← he,matrix_action hq]

theorem from_identity (hM : 6 ≤ M) {g t : MatrixPose} (hi : g.1 = 1) (ha : enters B g)
    (hz : exits M B t) (hw : JoinedIn (legal M B) g t) : moves M B := by
  let _ : LocallyPathConnectedSpace (↥unitInterval) :=
    Convex.locallyPathConnectedSpace ℝ (convex_Icc 0 1)
  have hr (u : ↥unitInterval) : (hw.somePath u).1 ∈ SO := (hw.somePath_mem u).1
  have hd (u : ↥unitInterval) (q : Q) (hq : q ∈ face) (eq : matrixOf q = (hw.somePath u).1) :
      (q,(hw.somePath u).2) ∈ settings M B := by
    refine ⟨hq,?_⟩
    intro p hp
    rw [world_rep hq eq]
    exact (corridor_iff hM _).mp ((hw.somePath_mem u).2 p hp)
  obtain ⟨q,hq,eq,path⟩ := lift_reachability hw.somePath hw.somePath.continuous hr
    (settings M B) hd 0 1 north_face (by rw [Path.source,hi,matrix_north])
  rw [Path.source,Path.target] at path
  rw [Path.target] at eq
  refine ⟨_,_,⟨rfl,?_⟩,?_,path⟩
  · intro p hp
    have h := ha p hp
    rw [← world_rep north_face (matrix_north.trans hi.symm)] at h
    exact ⟨h.1,h.2.2.1,h.2.2.2.2⟩
  · intro p hp
    rw [world_rep hq eq]
    exact ⟨(hz p hp).1,(hz p hp).2.2.1⟩

end
end OrourkeSofa.Remote
