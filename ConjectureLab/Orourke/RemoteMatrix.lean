module

public import ConjectureLab.Orourke.RemoteRounding

/-!
# Polynomial formula for the rotation, including the first column
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid
open scoped Quaternion

noncomputable section

def matrixAction (q : Q) (p : P) : P :=
  let a := q 0
  let b := q 1
  let c := q 2
  let d := q 3
  ![(a^2+b^2-c^2-d^2)*p 0 + 2*(b*c-a*d)*p 1 + 2*(b*d+a*c)*p 2,
    2*(b*c+a*d)*p 0 + (a^2-b^2+c^2-d^2)*p 1 + 2*(c*d-a*b)*p 2,
    2*(b*d-a*c)*p 0 + 2*(c*d+a*b)*p 1 + (a^2-b^2-c^2+d^2)*p 2]

lemma polynomial_action (q : Q) (p : P) :
    vec (quat q * pureVec p * star (quat q)) = matrixAction q p := by
  funext i
  fin_cases i <;> simp [vec, quat, pureVec, matrixAction] <;> ring

lemma turn_scale (q w : ℍ) : turn q w = (‖q‖^2)⁻¹ • (q * w * star q) := by
  have hs (t : ℝ) : star (t • q) = t • star q := by ext <;> simp
  rw [turn, direction, hs, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, sq, mul_inv]

lemma vec_scale (s : ℝ) (w : ℍ) : vec (s • w) = s • vec w := by
  funext i
  fin_cases i <;> rfl

theorem rotation_matrix {q : Q} (hq : q ∈ face) (p : P) :
    rot q p = (‖quat q‖^2)⁻¹ • matrixAction q p := by
  rw [rot_face hq,turn_scale,vec_scale,polynomial_action]

def basisX : P := ![1,0,0]
def column (q : Q) := rot q basisX

lemma unit_basis : ‖pureVec basisX‖ = 1 := by
  have h : ‖pureVec basisX‖^2 = 1 := by rw [qnorm]; norm_num [basisX,pureVec]
  nlinarith [norm_nonneg (pureVec basisX)]

lemma column_bound {q : Q} (hq : q ∈ face) (i : Fin 3) : column q i ≤ 1 := by
  have ht := turn_preserves (lt_of_lt_of_le zero_lt_one (face_norm hq)) (pureVec basisX) 0
  have he : turn (quat q) 0 = 0 := by simp [turn]
  rw [he, sub_zero,sub_zero,unit_basis] at ht
  rw [column,rot_face hq]
  exact (vec_bound _ i).trans_eq ht

lemma column_error {q r : Q} (hq : q ∈ face) (hr : r ∈ face)
    (hd : ‖quat q - quat r‖ ≤ Real.sqrt 3 / 80) (i : Fin 3) :
    column q i - column r i ≤ 1/10 := by
  have h := pair_difference zero_lt_one (face_norm hq) (face_norm hr)
    (pureVec basisX) (pureVec basisX)
  rw [sub_self,norm_zero,zero_add,div_one,unit_basis,mul_one] at h
  have hp := (vec_bound _ i).trans h
  rw [vec_sub] at hp
  rw [column,column,rot_face hq,rot_face hr]
  have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

end
end OrourkeSofa.Remote
