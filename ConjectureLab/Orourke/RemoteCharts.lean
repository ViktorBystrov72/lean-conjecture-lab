module

public import ConjectureLab.Orourke.RemoteSO3

/-!
# Four polynomial rotation charts

The kth vector is the kth column of the symmetric matrix 4 u uᵀ for a
unit quaternion u representing the rotation. We derive it from the matrix
entries without assuming such a quaternion exists. Orthogonality and the
cofactor identities prove all four inverse formulae.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix

noncomputable section

def liftCol (R : Mat) (k : Fin 4) : Q :=
  let a := R 0 0
  let b := R 0 1
  let c := R 0 2
  let d := R 1 0
  let e := R 1 1
  let f := R 1 2
  let g := R 2 0
  let h := R 2 1
  let i := R 2 2
  ![![1+a+e+i, h-f, c-g, d-b],
    ![h-f, 1+a-e-i, b+d, c+g],
    ![c-g, b+d, 1-a+e-i, f+h],
    ![d-b, c+g, f+h, 1-a-e+i]] k

lemma some_chart (R : Mat) : ∃ k, liftCol R k k ≠ 0 := by
  by_contra! h
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  simp [liftCol] at h₀ h₁ h₂ h₃
  linarith

lemma lift_cont (k : Fin 4) : Continuous (fun R => liftCol R k) := by
  have hc (i j : Fin 3) : Continuous (fun R : Mat => R i j) := continuous_id.matrix_elem i j
  apply continuous_pi
  intro i
  fin_cases i <;> fin_cases k <;> simp [liftCol] <;> fun_prop

lemma cofactor {R : Mat} (h : R ∈ SO) : R.adjugate = Rᵀ := by
  obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp h
  have hr := (mem_orthogonalGroup_iff _ _).mp ho
  calc
    R.adjugate = R.adjugate * (R * Rᵀ) := by rw [hr,mul_one]
    _ = Rᵀ := by rw [← Matrix.mul_assoc,adjugate_mul,hd,one_smul,one_mul]

set_option maxHeartbeats 3600000 in
theorem inverse_charts {R : Mat} (h : R ∈ SO) (k : Fin 4) :
    weight (liftCol R k) = 4 * liftCol R k k ∧
    numerator (liftCol R k) = (4 * liftCol R k k) • R := by
  have ho := (mem_specialOrthogonalGroup_iff.mp h).1
  have hr := (mem_orthogonalGroup_iff _ _).mp ho
  have hc := (mem_orthogonalGroup_iff' _ _).mp ho
  have ha := cofactor h
  rw [adjugate_fin_three] at ha
  have r00 := congr_arg (fun X : Mat => X 0 0) hr
  have r01 := congr_arg (fun X : Mat => X 0 1) hr
  have r02 := congr_arg (fun X : Mat => X 0 2) hr
  have r11 := congr_arg (fun X : Mat => X 1 1) hr
  have r12 := congr_arg (fun X : Mat => X 1 2) hr
  have r22 := congr_arg (fun X : Mat => X 2 2) hr
  have c00 := congr_arg (fun X : Mat => X 0 0) hc
  have c01 := congr_arg (fun X : Mat => X 0 1) hc
  have c02 := congr_arg (fun X : Mat => X 0 2) hc
  have c11 := congr_arg (fun X : Mat => X 1 1) hc
  have c12 := congr_arg (fun X : Mat => X 1 2) hc
  have a00 := congr_arg (fun X : Mat => X 0 0) ha
  have a01 := congr_arg (fun X : Mat => X 1 0) ha
  have a02 := congr_arg (fun X : Mat => X 2 0) ha
  have a10 := congr_arg (fun X : Mat => X 0 1) ha
  have a11 := congr_arg (fun X : Mat => X 1 1) ha
  have a12 := congr_arg (fun X : Mat => X 2 1) ha
  have a20 := congr_arg (fun X : Mat => X 0 2) ha
  have a21 := congr_arg (fun X : Mat => X 1 2) ha
  have a22 := congr_arg (fun X : Mat => X 2 2) ha
  simp [Matrix.mul_apply,Fin.sum_univ_succ] at r00 r01 r02 r11 r12 r22 c00 c01 c02 c11 c12
  simp at a00 a01 a02 a10 a11 a12 a20 a21 a22
  fin_cases k <;> constructor
  · simp [weight,liftCol]
    linear_combination r00 + r11 + r22 + 2 * a00 + 2 * a11 + 2 * a22
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [liftCol,numerator]
    · linear_combination -r00 + r11 + r22 - 2 * c00 + 2 * a00 - 2 * a11 - 2 * a22
    · linear_combination -2 * r01 - 2 * c01 + 2 * a01 + 2 * a10
    · linear_combination -2 * r02 - 2 * c02 + 2 * a02 + 2 * a20
    · linear_combination -2 * r01 - 2 * c01 + 2 * a01 + 2 * a10
    · linear_combination r00 - r11 + r22 - 2 * c11 - 2 * a00 + 2 * a11 - 2 * a22
    · linear_combination -2 * r12 - 2 * c12 + 2 * a12 + 2 * a21
    · linear_combination -2 * r02 - 2 * c02 + 2 * a02 + 2 * a20
    · linear_combination -2 * r12 - 2 * c12 + 2 * a12 + 2 * a21
    · linear_combination -r00 - r11 - 3 * r22 + 2 * c00 + 2 * c11 - 2 * a00 - 2 * a11 + 2 * a22
  · simp [weight,liftCol]
    linear_combination r00 + r11 + r22 + 2 * a00 - 2 * a11 - 2 * a22
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [liftCol,numerator]
    · linear_combination -r00 + r11 + r22 - 2 * c00 + 2 * a00 + 2 * a11 + 2 * a22
    · linear_combination 2 * r01 - 2 * c01 + 2 * a01 - 2 * a10
    · linear_combination 2 * r02 - 2 * c02 + 2 * a02 - 2 * a20
    · linear_combination -2 * r01 + 2 * c01 - 2 * a01 + 2 * a10
    · linear_combination -r00 + r11 - r22 + 2 * c11 + 2 * a00 + 2 * a11 - 2 * a22
    · linear_combination 2 * r12 + 2 * c12 + 2 * a12 + 2 * a21
    · linear_combination -2 * r02 + 2 * c02 - 2 * a02 + 2 * a20
    · linear_combination 2 * r12 + 2 * c12 + 2 * a12 + 2 * a21
    · linear_combination r00 + r11 + 3 * r22 - 2 * c00 - 2 * c11 + 2 * a00 - 2 * a11 + 2 * a22
  · simp [weight,liftCol]
    linear_combination r00 + r11 + r22 - 2 * a00 + 2 * a11 - 2 * a22
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [liftCol,numerator]
    · linear_combination r00 - r11 - r22 + 2 * c00 + 2 * a00 + 2 * a11 - 2 * a22
    · linear_combination -2 * r01 + 2 * c01 + 2 * a01 - 2 * a10
    · linear_combination 2 * r02 + 2 * c02 + 2 * a02 + 2 * a20
    · linear_combination 2 * r01 - 2 * c01 - 2 * a01 + 2 * a10
    · linear_combination r00 - r11 + r22 - 2 * c11 + 2 * a00 + 2 * a11 + 2 * a22
    · linear_combination 2 * r12 - 2 * c12 + 2 * a12 - 2 * a21
    · linear_combination 2 * r02 + 2 * c02 + 2 * a02 + 2 * a20
    · linear_combination -2 * r12 + 2 * c12 - 2 * a12 + 2 * a21
    · linear_combination r00 + r11 + 3 * r22 - 2 * c00 - 2 * c11 - 2 * a00 + 2 * a11 + 2 * a22
  · simp [weight,liftCol]
    linear_combination r00 + r11 + r22 - 2 * a00 - 2 * a11 + 2 * a22
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [liftCol,numerator]
    · linear_combination r00 - r11 - r22 + 2 * c00 + 2 * a00 - 2 * a11 + 2 * a22
    · linear_combination 2 * r01 + 2 * c01 + 2 * a01 + 2 * a10
    · linear_combination -2 * r02 + 2 * c02 + 2 * a02 - 2 * a20
    · linear_combination 2 * r01 + 2 * c01 + 2 * a01 + 2 * a10
    · linear_combination -r00 + r11 - r22 + 2 * c11 - 2 * a00 + 2 * a11 + 2 * a22
    · linear_combination -2 * r12 + 2 * c12 + 2 * a12 - 2 * a21
    · linear_combination 2 * r02 - 2 * c02 - 2 * a02 + 2 * a20
    · linear_combination 2 * r12 - 2 * c12 - 2 * a12 + 2 * a21
    · linear_combination -r00 - r11 - 3 * r22 + 2 * c00 + 2 * c11 + 2 * a00 + 2 * a11 + 2 * a22

lemma matrix_inverse_chart {R : Mat} (h : R ∈ SO) {k : Fin 4} (hk : liftCol R k k ≠ 0) :
    matrixOf (liftCol R k) = R := by
  obtain ⟨e,f⟩ := inverse_charts h k
  rw [matrixOf,e,f,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hk),one_smul]

end
end OrourkeSofa.Remote
