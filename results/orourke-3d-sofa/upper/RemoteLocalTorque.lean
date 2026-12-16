import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RemoteTransfer

/-!
# Torque compensation on an arbitrary set of orientations

The two measures are the positive and negative contact measures already
restricted to the rotations under consideration. The hypotheses are the
two components of a local torque balance, not its global existence.
-/

namespace OrourkeSofa.Remote.LocalTorque

open Matrix MeasureTheory Filter Set
noncomputable section

def projection (u : P) := u 2 - u 0

theorem width_x (u : P) : projection (u ⨯₃ ![1,0,0]) = -u 1 := by
  simp [projection,cross_apply]

theorem height (u : P) : projection (u ⨯₃ ![0,1,0]) = u 0 + u 2 := by
  simp [projection,cross_apply]

theorem width_z (u : P) : projection (u ⨯₃ ![0,0,1]) = -u 1 := by
  simp [projection,cross_apply]

theorem opposite (p q : P) :
    ((p-q) ⨯₃ ![0,1,0]) = ![q 2-p 2,0,-(q 0-p 0)] := by
  rw [cross_apply]
  simp [sub_eq_add_neg,add_comm]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {T : α → P} {A B : β → ℝ}

def balance (μ : Measure α) (ν : Measure β) (T : α → P) (A B : β → ℝ) : Prop :=
  (∫ x, T x 0 ∂μ) + (∫ x, B x ∂ν) = 0 ∧
  (∫ x, T x 2 ∂μ) - (∫ x, A x ∂ν) = 0

theorem local_identity (h : balance μ ν T A B)
    (i : Integrable (fun x => T x 0) μ) (j : Integrable (fun x => T x 2) μ)
    (a : Integrable A ν) (b : Integrable B ν) :
    (∫ x, A x+B x ∂ν) = ∫ x, projection (T x) ∂μ := by
  unfold projection
  rw [integral_add a b,integral_sub j i]
  linarith [h.1,h.2]

/-- An integral in the wrong direction cannot compensate a displacement.
No assumption on atoms of the rotation distribution is needed. -/
theorem vertical (h : balance μ ν T A B)
    (i : Integrable (fun x => T x 0) μ) (j : Integrable (fun x => T x 2) μ)
    (a : Integrable A ν) (b : Integrable B ν) (lo : 0 ≤ᵐ[ν] A) (hi : 0 ≤ᵐ[ν] B)
    (bad : (∫ x, projection (T x) ∂μ) ≤ 0) : ∀ᵐ x ∂ν, A x = 0 ∧ B x = 0 := by
  rw [← local_identity h i j a b,integral_add a b] at bad
  have r := integral_nonneg_of_ae lo
  have s := integral_nonneg_of_ae hi
  have ea := (integral_eq_zero_iff_of_nonneg_ae lo a).mp (by linarith)
  have eb := (integral_eq_zero_iff_of_nonneg_ae hi b).mp (by linarith)
  filter_upwards [ea,eb] with x hx hy
  exact ⟨hx,hy⟩

theorem mass [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : balance μ ν T A B) (i : Integrable (fun x => T x 0) μ)
    (j : Integrable (fun x => T x 2) μ) (a : Integrable A ν) (b : Integrable B ν)
    {d L : ℝ} (lo : ∀ᵐ x ∂ν, d ≤ A x+B x) (hi : ∀ᵐ x ∂μ, projection (T x) ≤ L) :
    d * ν.real univ ≤ L * μ.real univ := by
  have e : (∫ _ : β, d ∂ν) ≤ ∫ _ : α, L ∂μ := by
    refine (integral_mono_ae (integrable_const d) (a.add b) lo).trans ?_
    change (∫ x, A x+B x ∂ν) ≤ _
    rw [local_identity h i j a b]
    exact integral_mono_ae (j.sub i) (integrable_const L) hi
  simpa only [integral_const,smul_eq_mul,mul_comm] using e

theorem vertices {p q : P} (x : p 0 ≤ 0) (x' : 0 ≤ q 0) (z : p 2 ≤ 1) (z' : 1 ≤ q 2)
    (y : p 1 = 1) {M : ℝ} (y' : q 1 = M+1) (a : q 0-p 0 = 0) (b : q 2-p 2 = 0) :
    p = ![0,1,1] ∧ q = ![0,M+1,1] := by
  constructor <;> funext i <;> fin_cases i <;> simp <;> linarith

/-- Each ordinary branch is a chord of coordinate width one.
At clear length four the squared diameter bound is 33. -/
theorem bound (u : P) (hd : sqDist 0 u ≤ 33) {T : P}
    (ord : (u 0 = 1 ∧ T = u ⨯₃ ![1,0,0]) ∨
      (u 1 = 1 ∧ T = u ⨯₃ ![0,1,0]) ∨ (u 2 = 1 ∧ T = u ⨯₃ ![0,0,1])) :
    (T 2)^2+(T 0)^2 ≤ 32 := by
  simp only [sqDist,Pi.zero_apply,sub_zero] at hd
  rcases ord with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;> rw [e] at hd <;>
    simp [cross_apply] <;> linarith [sq_nonneg (u 0),sq_nonneg (u 2)]

theorem projected_bound (t : P) (h : (t 2)^2+(t 0)^2 ≤ 32) : projection t ≤ 8 := by
  unfold projection
  nlinarith only [h,sq_nonneg (t 2+t 0),sq_nonneg (t 2-t 0-8)]

theorem dual (t : P) (h : (t 2)^2+(t 0)^2 ≤ 32) (u v : ℝ) :
    u*t 2-v*t 0 ≤ Real.sqrt (32*(u^2+v^2)) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ u^2+v^2 by positivity),
    sq_nonneg (u*t 0+v*t 2)]

theorem vector_mass [IsFiniteMeasure μ] (h : balance μ ν T A B)
    (i : Integrable (fun x => T x 0) μ) (j : Integrable (fun x => T x 2) μ)
    (boundT : ∀ᵐ x ∂μ, (T x 2)^2+(T x 0)^2 ≤ 32) :
    (∫ x, A x ∂ν)^2+(∫ x, B x ∂ν)^2 ≤ 32*(μ.real univ)^2 := by
  let u := ∫ x, A x ∂ν
  let v := ∫ x, B x ∂ν
  have le : (∫ x, u*T x 2-v*T x 0 ∂μ) ≤ ∫ _ : α, Real.sqrt (32*(u^2+v^2)) ∂μ := by
    refine integral_mono_ae ((j.const_mul u).sub (i.const_mul v)) (integrable_const _) ?_
    filter_upwards [boundT] with x hx
    exact dual _ hx u v
  have a : (∫ x, T x 0 ∂μ) = -v := eq_neg_of_add_eq_zero_left h.1
  have b : (∫ x, T x 2 ∂μ) = u := sub_eq_zero.mp h.2
  rw [integral_sub (j.const_mul u) (i.const_mul v),integral_const_mul,
    integral_const_mul,a,b,integral_const,smul_eq_mul] at le
  have e : u^2+v^2 ≤ μ.real univ*Real.sqrt (32*(u^2+v^2)) := by linarith only [le]
  have r := pow_le_pow_left₀ (by positivity : 0 ≤ u^2+v^2) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at r
  change u^2+v^2 ≤ _
  by_contra! bad
  have pos : 0 < u^2+v^2 := lt_of_le_of_lt (by positivity) bad
  linarith only [r,mul_lt_mul_of_pos_left bad pos]

#print axioms width_x
#print axioms height
#print axioms width_z
#print axioms opposite
#print axioms local_identity
#print axioms vertical
#print axioms mass
#print axioms vertices
#print axioms bound
#print axioms projected_bound
#print axioms dual
#print axioms vector_mass

end
end OrourkeSofa.Remote.LocalTorque
