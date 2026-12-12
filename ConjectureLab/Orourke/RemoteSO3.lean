module

public import ConjectureLab.Orourke.RemoteMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.LinearCombination

/-!
# Rotation matrices from signed quaternion coordinates

The group is Mathlib's special orthogonal group for real 3 by 3
matrices. Its defining equations are orthogonality and determinant one.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix

noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev SO := specialOrthogonalGroup (Fin 3) ℝ

def weight (q : Q) := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

def numerator (q : Q) : Mat :=
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  !![a^2+b^2-c^2-d^2, 2*(b*c-a*d), 2*(b*d+a*c);
    2*(b*c+a*d), a^2-b^2+c^2-d^2, 2*(c*d-a*b);
    2*(b*d-a*c), 2*(c*d+a*b), a^2-b^2-c^2+d^2]

def matrixOf (q : Q) := (weight q)⁻¹ • numerator q

lemma weight_norm (q : Q) : weight q = ‖quat q‖^2 := (qnorm (quat q)).symm

lemma weight_pos {q : Q} (h : q ∈ face) : 0 < weight q := by
  rw [weight_norm]
  exact pow_pos (zero_lt_one.trans_le (face_norm h)) _

lemma numerator_action (q : Q) (p : P) : numerator q *ᵥ p = matrixAction q p := by
  funext i
  fin_cases i <;> simp [numerator,matrixAction,mulVec,dotProduct,Fin.sum_univ_succ,add_assoc]

lemma matrix_action {q : Q} (h : q ∈ face) (p : P) : matrixOf q *ᵥ p = rot q p := by
  rw [matrixOf, weight_norm, smul_mulVec,numerator_action, rotation_matrix h]

lemma numerator_cont : Continuous numerator := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [numerator] <;> fun_prop

lemma matrix_cont : ContinuousOn matrixOf face := by
  have h : Continuous weight := by unfold weight; fun_prop
  exact (h.continuousOn.inv₀ (fun _ hq => (weight_pos hq).ne')).smul numerator_cont.continuousOn

set_option maxHeartbeats 800000 in
lemma numerator_orthogonal (q : Q) :
    numerator q * (numerator q)ᵀ = weight q ^ 2 • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [numerator,weight,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 800000 in
lemma numerator_det (q : Q) : (numerator q).det = weight q ^ 3 := by
  rw [det_fin_three]
  simp [numerator,weight]
  ring

theorem matrix_mem {q : Q} (h : q ∈ face) : matrixOf q ∈ SO := by
  have hw := (weight_pos h).ne'
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff]
  constructor
  · rw [matrixOf,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,numerator_orthogonal,
      smul_smul,smul_smul,← sq,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hw),one_smul]
  · rw [matrixOf,Matrix.det_smul,Fintype.card_fin,numerator_det,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 3 hw)]

lemma matrix_north : matrixOf north = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixOf,weight,numerator,north,Matrix.one_apply]

lemma weight_scale (s : ℝ) (q : Q) : weight (s • q) = s^2 * weight q := by
  simp [weight]
  ring

lemma numerator_scale (s : ℝ) (q : Q) : numerator (s • q) = s^2 • numerator q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [numerator] <;> ring

lemma matrix_scale {s : ℝ} (hs : s ≠ 0) (q : Q) : matrixOf (s • q) = matrixOf q := by
  rw [matrixOf,weight_scale,numerator_scale,smul_smul,mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hs),one_mul,matrixOf]

lemma matrix_neg (q : Q) : matrixOf (-q) = matrixOf q := by
  simpa only [neg_one_smul] using matrix_scale (by norm_num : (-1 : ℝ) ≠ 0) q

end
end OrourkeSofa.Remote
