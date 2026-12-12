module

public import ConjectureLab.Orourke.RemoteLine

/-!
# Movements with arbitrary clear separation

We choose material coordinates parallel to the entrance orientation.
The body need not be inside a predetermined bounded box. The distances
below are squared Euclidean distances in physical coordinates.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid Translation
open scoped Quaternion

noncomputable section

def world (g : Pose) (x : P) : P := rot g.1 x + g.2

def settings (M : ℝ) (B : Set P) : Set Pose := {g | g.1 ∈ face ∧ ∀ p ∈ B,
  Fits M (world g p 0) (world g p 1) (world g p 2)}

def leaves (M : ℝ) (B : Set P) (g : Pose) : Prop :=
  ∀ p ∈ B, 0 ≤ world g p 0 ∧ M+1 ≤ world g p 1

def moves (M : ℝ) (B : Set P) : Prop :=
  ∃ g h, entry B g ∧ leaves M B h ∧ JoinedIn (settings M B) g h

def clears (M : ℝ) (B : Set P) : Prop :=
  ∃ g h, entry B g ∧ leaves M B h ∧ (∀ p ∈ B, 1 ≤ world h p 2) ∧
    JoinedIn (settings M B) g h

lemma clears.moves {M : ℝ} {B : Set P} (h : clears M B) : moves M B := by
  obtain ⟨g,t,hg,ht,_,hc⟩ := h
  exact ⟨g,t,hg,ht,hc⟩

lemma seven (B : Set P) : moves 7 B ↔ passage B := by
  have h : leaves 7 B = exitArm B := by
    unfold leaves exitArm world
    norm_num
  unfold moves passage
  rw [h]
  rfl

lemma strong_seven (B : Set P) : clears 7 B ↔ strongPassage B := by
  have h : leaves 7 B = exitArm B := by
    unfold leaves exitArm world
    norm_num
  unfold clears strongPassage
  rw [h]
  rfl

lemma continuous_world : Continuous (fun z : Pose × P => world z.1 z.2) :=
  (rot_cont.comp (continuous_fst.fst.prodMk continuous_snd)).add continuous_fst.snd

lemma pose_coord (p : P) (i : Fin 3) : Continuous (fun g : Pose => world g p i) :=
  ((coord_cont i).comp (continuous_fst.prodMk (continuous_const (y:=p)))).add
    ((continuous_apply i).comp continuous_snd)

lemma body_coord (g : Pose) (i : Fin 3) : Continuous (fun p : P => world g p i) :=
  ((coord_cont i).comp ((continuous_const (y:=g.1)).prodMk continuous_id)).add
    (continuous_const (y:=g.2 i))

def high (B : Set P) (g : Pose) : ℝ := maximum B g.1 1 + g.2 1
def low (B : Set P) (g : Pose) : ℝ := minimum B g.1 1 + g.2 1

variable {B : Set P} {M : ℝ} {g : Pose}

lemma high_cont (hc : IsCompact B) : Continuous (high B) :=
  ((hc.continuous_sSup (f:=fun q p => rot q p 1) (coord_cont 1)).comp continuous_fst).add
    ((continuous_apply 1).comp continuous_snd)

lemma low_cont (hc : IsCompact B) : Continuous (low B) :=
  ((hc.continuous_sInf (f:=fun q p => rot q p 1) (coord_cont 1)).comp continuous_fst).add
    ((continuous_apply 1).comp continuous_snd)

lemma height_bounds (hc : IsCompact B) {p : P} (hp : p ∈ B) (g : Pose) :
    low B g ≤ world g p 1 ∧ world g p 1 ≤ high B g :=
  ⟨add_le_add_left (bounds hc hp g.1 1).1 _,add_le_add_left (bounds hc hp g.1 1).2 _⟩

lemma high_point (hc : IsCompact B) (he : B.Nonempty) (g : Pose) :
    ∃ p ∈ B, world g p 1 = high B g := by
  obtain ⟨p,hp⟩ := attained_max hc he g.1 1
  exact ⟨p,p.property,congr_arg (· + g.2 1) hp⟩

lemma low_point (hc : IsCompact B) (he : B.Nonempty) (g : Pose) :
    ∃ p ∈ B, world g p 1 = low B g := by
  obtain ⟨p,hp⟩ := attained_min hc he g.1 1
  exact ⟨p,p.property,congr_arg (· + g.2 1) hp⟩

def sqDist (p q : P) : ℝ :=
  (q 0-p 0)^2 + (q 1-p 1)^2 + (q 2-p 2)^2

lemma zero_real_action (q : Q) (p : P) :
    (quat q * pureVec p * star (quat q)).re = 0 := by
  simp [quat,pureVec]
  ring

lemma pure_turn {q : Q} (hq : q ∈ face) (x : P) :
    pureVec (rot q x) = turn (quat q) (pureVec x) := by
  have hr : (turn (quat q) (pureVec x)).re = 0 := by
    rw [turn_scale]
    change (‖quat q‖^2)⁻¹ * (quat q * pureVec x * star (quat q)).re = 0
    rw [zero_real_action,mul_zero]
  rw [rot_face hq]
  ext
  · exact hr.symm
  · rfl
  · rfl
  · rfl

lemma dist_norm (x y : P) : sqDist x y = ‖pureVec y - pureVec x‖^2 := by
  rw [qnorm]
  simp [sqDist, pureVec]

theorem rigid (hg : g.1 ∈ face) (x y : P) : sqDist (world g x) (world g y) = sqDist x y := by
  have e (i : Fin 3) : world g y i - world g x i = rot g.1 y i - rot g.1 x i := by
    simp [world]
  unfold sqDist
  rw [e,e,e]
  change sqDist (rot g.1 x) (rot g.1 y) = sqDist x y
  rw [dist_norm, pure_turn hg, pure_turn hg, turn_preserves
    (lt_of_lt_of_le zero_lt_one (face_norm hg)),dist_norm]

lemma initial_position {B : Set P} (he : entry B g) (p : P) (i : Fin 3) :
    world g p i = p i + g.2 i := by simp [world,he.1,north_rot]

def narrow (B : Set P) : Prop := ∀ p ∈ B, ∀ r ∈ B,
    |p 1 - r 1| ≤ 1 ∧ |p 2 - r 2| ≤ 1

lemma entry_narrow (hg : g ∈ settings M B) (he : entry B g) : narrow B := by
  intro p hp r hr
  have hy := (hg.2 p hp).2.1
  have hY := (hg.2 r hr).2.1
  have hz := (hg.2 p hp).2.2.2.1
  have hZ := (hg.2 r hr).2.2.2.1
  have h₁ : world g p 1 ≤ 1 := (he.2 p hp).2.1
  have h₂ : world g r 1 ≤ 1 := (he.2 r hr).2.1
  have h₃ : world g p 2 ≤ 1 := (he.2 p hp).2.2
  have h₄ : world g r 2 ≤ 1 := (he.2 r hr).2.2
  simp only [initial_position he] at hy hY hz hZ h₁ h₂ h₃ h₄
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

end
end OrourkeSofa.Remote
