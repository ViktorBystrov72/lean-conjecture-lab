module

public import ConjectureLab.Orourke.RemoteGrid
public import ConjectureLab.Orourke.RemoteGraph
public import ConjectureLab.Orourke.Translation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Continuous poses in the representative corridor of clear length seven

The material is in the entrance box after translating it in its own
coordinates. A rotation is represented by a signed quaternion on the
boundary of the four-dimensional coordinate cube. A pose consists of
that representative and a translation. A passage is a path in this
actual pose space subject to the pointwise wall predicate.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid
open scoped Quaternion

noncomputable section

abbrev P := Fin 3 → ℝ
abbrev Q := Fin 4 → ℝ
abbrev Pose := Q × P

def box : Set P := {p | (0 ≤ p 0 ∧ p 0 ≤ 6) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1) ∧
    (0 ≤ p 2 ∧ p 2 ≤ 1)}

def face : Set Q := {q | (∀ i, |q i| ≤ 1) ∧ ∃ i, |q i| = 1}

def north : Q := ![1,0,0,0]

def quat (q : Q) : ℍ := ⟨q 0, q 1, q 2, q 3⟩
def pureVec (p : P) : ℍ := ⟨0, p 0, p 1, p 2⟩
def vec (x : ℍ) : P := ![x.imI,x.imJ,x.imK]

lemma vec_pure (p : P) : vec (pureVec p) = p := by
  funext i
  fin_cases i <;> rfl

lemma qnorm (q : ℍ) : ‖q‖^2 = q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

lemma face_norm {q : Q} (hq : q ∈ face) : 1 ≤ ‖quat q‖ := by
  obtain ⟨i, hi⟩ := hq.2
  have hs : (q i)^2 = 1 := by rw [← sq_abs, hi, one_pow]
  have H := qnorm (quat q)
  change ‖quat q‖^2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 at H
  apply le_of_sq_le_sq _ (norm_nonneg _)
  fin_cases i <;>
    linarith! [sq_nonneg (q 0),sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]

lemma pair_diameter {p r : P} (hp : p ∈ box) (hr : r ∈ box) :
    ‖pureVec p - pureVec r‖ ≤ Real.sqrt 38 := by
  rcases hp with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  rcases hr with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr
  rw [qnorm]
  change (0-0:ℝ)^2 + (p 0-r 0)^2 + (p 1-r 1)^2 + (p 2-r 2)^2 ≤ 38
  have h (a b x : ℝ) (h₁ : -x ≤ a-b) (h₂ : a-b ≤ x) : (a-b)^2 ≤ x^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
  linarith [h (p 0) (r 0) 6 (by linarith) (by linarith),
    h (p 1) (r 1) 1 (by linarith) (by linarith), h (p 2) (r 2) 1 (by linarith) (by linarith)]

/-- Use a continuous extension away from the cube boundary. -/
def spin (q : Q) : ℍ := (max 1 ‖quat q‖)⁻¹ • quat q

def rot (q : Q) (p : P) : P := vec (spin q * pureVec p * star (spin q))

lemma rot_face {q : Q} (h : q ∈ face) (p : P) :
    rot q p = vec (turn (quat q) (pureVec p)) := by
  simp only [rot, spin, max_eq_right (face_norm h), turn, direction]

lemma north_rot (p : P) : rot north p = p := by
  have h : quat north = 1 := rfl
  simp [rot, spin, h, vec_pure]

lemma rot_smul (q : Q) (p : P) (s : ℝ) : rot q (s • p) = s • rot q p := by
  have hp : pureVec (s • p) = s • pureVec p := by
    ext <;> simp [pureVec]
  rw [rot, hp, mul_smul_comm, smul_mul_assoc,rot]
  funext i
  fin_cases i <;> rfl

lemma quat_cont : Continuous quat := by
  have he : quat = fun q => Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 q) := by
    funext q
    apply Quaternion.linearIsometryEquivTuple.injective
    rw [Quaternion.linearIsometryEquivTuple.apply_symm_apply]
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp (PiLp.continuous_toLp 2 _)

lemma pure_cont : Continuous pureVec := by
  let f : P → Q := fun x => ![0,x 0,x 1,x 2]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [f] <;> fun_prop
  exact quat_cont.comp hf

lemma vec_cont : Continuous vec := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Quaternion.continuous_imI
  · exact Quaternion.continuous_imJ
  · exact Quaternion.continuous_imK

lemma spin_cont : Continuous spin :=
  (((continuous_const.max quat_cont.norm).inv₀
    (fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))).smul quat_cont)

lemma rot_cont : Continuous (fun z : Q × P => rot z.1 z.2) :=
  vec_cont.comp (((spin_cont.comp continuous_fst).mul (pure_cont.comp continuous_snd)).mul
    (spin_cont.comp continuous_fst).star)

lemma coord_cont (i : Fin 3) : Continuous (fun z : Q × P => rot z.1 z.2 i) :=
  (continuous_apply i).comp rot_cont

lemma rot_sub {q : Q} (hq : q ∈ face) (x y : P) :
    rot q x - rot q y = vec (turn (quat q) (pureVec x - pureVec y)) := by
  rw [rot_face hq, rot_face hq]
  simp only [turn, mul_sub, sub_mul]
  funext i
  fin_cases i <;> rfl

lemma vec_bound (q : ℍ) (i : Fin 3) : vec q i ≤ ‖q‖ := by
  obtain ⟨a,b,c⟩ := imag_le_norm q
  fin_cases i
  · exact (le_abs_self _).trans a
  · exact (le_abs_self _).trans b
  · exact (le_abs_self _).trans c

theorem coord_span {q : Q} (hq : q ∈ face) {x y : P}
    (hx : x ∈ box) (hy : y ∈ box) (i : Fin 3) : rot q x i - rot q y i < 7 := by
  have h := turn_preserves (lt_of_lt_of_le zero_lt_one (face_norm hq)) (pureVec x) (pureVec y)
  simp only [turn, ← sub_mul, ← mul_sub] at h
  rw [← Pi.sub_apply, rot_sub hq]
  refine lt_of_le_of_lt (vec_bound _ _) ?_
  rw [turn,h]
  exact (pair_diameter hx hy).trans_lt (by norm_num [Real.sqrt_lt])

/-- A lower label is false and an upper label is true. -/
def accepts {I : Type*} (label : Bool) (width : ℝ) (q : Q) (f : I → P) : Prop :=
  if label then Upper width (fun i => rot q (f i) 0) (fun i => rot q (f i) 1)
      (fun i => rot q (f i) 2)
  else Lower width (fun i => rot q (f i) 0) (fun i => rot q (f i) 1)
      (fun i => rot q (f i) 2)

def tall {I : Type*} (width : ℝ) (q : Q) (f : I → P) : Prop :=
  Slab width (fun i => rot q (f i) 1)

def positions (B : Set P) : Set Pose := {g | g.1 ∈ face ∧ ∀ p ∈ B,
  Translation.Fits 7 (rot g.1 p 0 + g.2 0) (rot g.1 p 1 + g.2 1)
    (rot g.1 p 2 + g.2 2)}

def entry (B : Set P) (g : Pose) : Prop := g.1 = north ∧ ∀ p ∈ B,
  rot g.1 p 0 + g.2 0 ≤ 0 ∧ rot g.1 p 1 + g.2 1 ≤ 1 ∧ rot g.1 p 2 + g.2 2 ≤ 1

def exitArm (B : Set P) (g : Pose) : Prop := ∀ p ∈ B,
  0 ≤ rot g.1 p 0 + g.2 0 ∧ 8 ≤ rot g.1 p 1 + g.2 1

def passage (B : Set P) : Prop :=
  ∃ g h, entry B g ∧ exitArm B h ∧ JoinedIn (positions B) g h

abbrev pts (B : Set P) : B → P := Subtype.val

end
end OrourkeSofa.Remote
