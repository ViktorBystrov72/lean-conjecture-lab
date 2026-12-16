import ConjectureLab.Orourke.RemoteSO3

/-! A segment on a quaternion facet that joins two switch rotations.
The width loss is quadratic, including when the active support changes. -/

namespace OrourkeSofa.Remote.TubeChord

open Set RemoteGrid
open scoped Quaternion

noncomputable section

def mix (q r : Q) (t : ℝ) : Q := (1 - t) • q + t • r

variable {q r : Q} {t : ℝ}

theorem in_face (hq : q ∈ face) (hr : r ∈ face)
    (hi : ∃ i, |q i| = 1 ∧ q i = r i) (ht : t ∈ Icc (0 : ℝ) 1) :
    mix q r t ∈ face := by
  obtain ⟨i, hi, he⟩ := hi
  refine ⟨fun j => ?_, i, ?_⟩
  · have ha := abs_le.mp (hq.1 j)
    have hb := abs_le.mp (hr.1 j)
    simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact abs_le.mpr ⟨by nlinarith [ht.1, ht.2, ha.1, hb.1],
      by nlinarith [ht.1, ht.2, ha.2, hb.2]⟩
  · rw [show mix q r t i = q i by
          simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← he]
          ring, hi]

theorem weight_mix (q r : Q) (t : ℝ) :
    weight (mix q r t) =
      (1-t) * weight q + t * weight r - t * (1-t) * weight (q-r) := by
  simp only [weight, mix, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem action_mix (q r : Q) (t : ℝ) (p : P) (i : Fin 3) :
    matrixAction (mix q r t) p i =
      (1-t) * matrixAction q p i + t * matrixAction r p i -
        t * (1-t) * matrixAction (q-r) p i := by
  fin_cases i <;> simp [matrixAction, mix] <;> ring

theorem action_sub (q : Q) (p s : P) (i : Fin 3) :
    matrixAction q (p-s) i = matrixAction q p i - matrixAction q s i := by
  fin_cases i <;> simp [matrixAction] <;> ring

theorem action_cap (q : Q) {p s : P} (hp : p ∈ box) (hs : s ∈ box) (i : Fin 3) :
    matrixAction q p i - matrixAction q s i ≤ 7 * weight q := by
  rw [← action_sub, ← polynomial_action, weight_norm]
  refine (vec_bound _ _).trans ?_
  have h : pureVec (p-s) = pureVec p - pureVec s := by
    ext <;> simp [pureVec]
  rw [norm_mul, norm_mul, Quaternion.norm_star, h]
  have hps : ‖pureVec p - pureVec s‖ ≤ 7 :=
    (pair_diameter hp hs).trans (by norm_num [Real.sqrt_le_iff])
  nlinarith [mul_le_mul_of_nonneg_right hps (sq_nonneg ‖quat q‖)]

theorem normalized (hq : q ∈ face) (p s : P) (i : Fin 3) (w : ℝ) :
    rot q p i - rot q s i ≤ w ↔
      matrixAction q p i - matrixAction q s i ≤ w * weight q := by
  rw [rotation_matrix hq, rotation_matrix hq, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_sub, ← weight_norm, ← div_eq_inv_mul,
    div_le_iff₀ (weight_pos hq)]

theorem quadratic {p s : P} (hp : p ∈ box) (hs : s ∈ box) (i : Fin 3)
    (hq : q ∈ face) (hr : r ∈ face) (hm : mix q r t ∈ face)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : rot q p i - rot q s i ≤ 1) (h₂ : rot r p i - rot r s i ≤ 1) :
    rot (mix q r t) p i - rot (mix q r t) s i ≤ 1 + 2 * weight (q-r) := by
  have ha := mul_le_mul_of_nonneg_left ((normalized hq p s i 1).mp h₁)
    (sub_nonneg.mpr ht.2)
  have hb := mul_le_mul_of_nonneg_left ((normalized hr p s i 1).mp h₂) ht.1
  have hc := mul_le_mul_of_nonneg_left (action_cap (q-r) hs hp i)
    (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have hw : 1 ≤ weight (mix q r t) := by
    rw [weight_norm]
    nlinarith [face_norm hm]
  have hd : 0 ≤ weight (q-r) := by rw [weight_norm]; positivity
  have hd' := mul_le_mul_of_nonneg_right hw hd
  have hd'' := mul_nonneg (sq_nonneg (2*t-1)) hd
  rw [normalized hm, action_mix, action_mix]
  linarith only [ha, hb, hc, hd', hd'', weight_mix q r t]

variable {I : Type*} {f : I → P}

theorem slab (hf : ∀ a, f a ∈ box) (i : Fin 3)
    (hq : q ∈ face) (hr : r ∈ face) (hm : mix q r t ∈ face)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : Slab 1 (fun a => rot q (f a) i))
    (h₂ : Slab 1 (fun a => rot r (f a) i)) :
    Slab (1 + 2 * weight (q-r)) (fun a => rot (mix q r t) (f a) i) :=
  fun a b => quadratic (hf a) (hf b) i hq hr hm ht (h₁ a b) (h₂ a b)

theorem both (hf : ∀ a, f a ∈ box)
    (hq : q ∈ face) (hr : r ∈ face) (hm : mix q r t ∈ face)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h₁ : accepts false 1 q f ∧ accepts true 1 q f)
    (h₂ : accepts false 1 r f ∧ accepts true 1 r f) :
    accepts false (1 + 2 * weight (q-r)) (mix q r t) f ∧
    accepts true (1 + 2 * weight (q-r)) (mix q r t) f := by
  simp only [accepts, Bool.false_eq_true, ↓reduceIte, both_iff] at *
  exact ⟨slab hf 0 hq hr hm ht h₁.1 h₂.1, slab hf 2 hq hr hm ht h₁.2 h₂.2⟩

theorem rounding :
    Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 38 / 40 + 1 / 2000 < 2 := by
  have h₃ : Real.sqrt 3 < 17321 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₁ : Real.sqrt (3 * 38) < 10678 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at h₁
  linarith

theorem neighbor {a n : ℝ} (hn : 0 < n) (ha : n * a ^ 2 ≤ 1 / 256^2)
    (hqr : weight (q-r) ≤ 12 * a ^ 2) :
    2 * weight (q-r) ≤ 1 / (2000*n) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hqr hn.le]

theorem fine {d n : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (h : n * d ≤ 1 / 2^18) :
    2 * (2 * Real.sqrt 3 * d) * Real.sqrt 38 ≤ 1 / (2000*n) := by
  rw [le_div_iff₀ (by positivity)]
  have hc : Real.sqrt 3 * Real.sqrt 38 ≤ 11 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [Real.sqrt_le_iff]
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hn.le hd)]

#print axioms in_face
#print axioms weight_mix
#print axioms action_mix
#print axioms action_sub
#print axioms action_cap
#print axioms normalized
#print axioms quadratic
#print axioms slab
#print axioms both
#print axioms rounding
#print axioms neighbor
#print axioms fine

end
end OrourkeSofa.Remote.TubeChord
