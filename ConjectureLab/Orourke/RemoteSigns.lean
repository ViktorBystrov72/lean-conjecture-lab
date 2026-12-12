module

public import ConjectureLab.Orourke.RemoteCharts

/-!
# Local representatives and the two possible signs
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix

noncomputable section

lemma face_iff (q : Q) : q ∈ face ↔ ‖q‖ = 1 := by
  constructor
  · rintro ⟨h,i,hi⟩
    have h₁ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun k => by rw [Real.norm_eq_abs]; exact h k)
    have h₂ := norm_le_pi_norm q i
    rw [Real.norm_eq_abs,hi] at h₂
    exact le_antisymm h₁ h₂
  · intro h
    have hu (i : Fin 4) : |q i| ≤ 1 := by simpa [h] using norm_le_pi_norm q i
    refine ⟨hu,?_⟩
    by_contra! h'
    have hlo : ‖q‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr
      (fun i => by rw [Real.norm_eq_abs]; exact (hu i).lt_of_ne (h' i))
    exact hlo.ne h

lemma face_neg {q : Q} (h : q ∈ face) : -q ∈ face := by
  rw [face_iff,norm_neg]
  exact (face_iff _).mp h

def radial (q : Q) := ‖q‖⁻¹ • q

lemma radial_face {q : Q} (h : q ≠ 0) : radial q ∈ face := by
  have hp := norm_pos_iff.mpr h
  rw [face_iff,radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

lemma radial_sign {q : Q} (h : q ∈ face) {s : ℝ} (hs : s ≠ 0) :
    radial (s • q) = q ∨ radial (s • q) = -q := by
  rw [radial,norm_smul,(face_iff q).mp h,mul_one,Real.norm_eq_abs,smul_smul]
  rcases hs.lt_or_gt with hs'|hs'
  · right
    rw [abs_of_neg hs',inv_neg,neg_mul,inv_mul_cancel₀ hs,neg_one_smul]
  · left
    rw [abs_of_pos hs',inv_mul_cancel₀ hs,one_smul]

set_option maxHeartbeats 1200000 in
theorem chart_composite {q : Q} (hq : q ∈ face) (k : Fin 4) :
    liftCol (matrixOf q) k = (4 * q k / weight q) • q := by
  have hw := (weight_pos hq).ne'
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [liftCol,matrixOf,numerator] <;> field_simp <;> (try unfold weight) <;> ring

def rep (k : Fin 4) (R : Mat) : Q := radial (liftCol R k)

lemma lift_ne {R : Mat} {k : Fin 4} (h : liftCol R k k ≠ 0) : liftCol R k ≠ 0 :=
  fun e => h (congr_fun e k)

theorem rep_matrix {R : Mat} (hr : R ∈ SO) {k : Fin 4} (h : liftCol R k k ≠ 0) :
    rep k R ∈ face ∧ matrixOf (rep k R) = R := by
  refine ⟨radial_face (lift_ne h),?_⟩
  rw [rep,radial,matrix_scale (inv_ne_zero (norm_ne_zero_iff.mpr (lift_ne h)))]
  exact matrix_inverse_chart hr h

theorem rep_sign {q : Q} (hq : q ∈ face) {R : Mat} (he : matrixOf q = R)
    {k : Fin 4} (h : liftCol R k k ≠ 0) : rep k R = q ∨ rep k R = -q := by
  subst R
  rw [rep,chart_composite hq]
  apply radial_sign hq
  intro hs
  have hz := lift_ne h
  rw [chart_composite hq,hs,zero_smul] at hz
  exact hz rfl

lemma rep_cont {X : Type*} [TopologicalSpace X] {f : X → Mat} (hf : Continuous f)
    {C : Set X} {k : Fin 4} (hC : ∀ x ∈ C, liftCol (f x) k k ≠ 0) :
    ContinuousOn (fun x => rep k (f x)) C := by
  have h := (lift_cont k).comp hf
  have hn : ∀ x ∈ C, ‖liftCol (f x) k‖ ≠ 0 :=
    fun x hx => norm_ne_zero_iff.mpr (lift_ne (hC x hx))
  exact (h.norm.continuousOn.inv₀ hn).smul h.continuousOn

end
end OrourkeSofa.Remote
