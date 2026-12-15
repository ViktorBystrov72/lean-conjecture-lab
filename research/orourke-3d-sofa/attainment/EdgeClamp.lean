import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Section compression at a tied gate

EDGE_CLAMP.md supplies the geometry, the choice of directions, the
compactness arguments and the construction of the contact law.
-/

open Set MeasureTheory Filter
noncomputable section

namespace OrourkeSofa.EdgeClamp

theorem forced (X n m f α β γ : ℝ)
    (pos : 0 < α) (hn : 0 ≤ β*n) (hm : 0 ≤ γ*m) (hx : 0 ≤ X)
    (relation : -X = α*f+β*n+γ*m) (face : 0 ≤ f) :
    X = 0 ∧ f = 0 ∧ β*n = 0 ∧ γ*m = 0 := by
  have hf := mul_nonneg pos.le face
  have z : α*f = 0 := by linarith only [relation,hn,hm,hx,hf]
  have zz := (mul_eq_zero.mp z).resolve_left pos.ne'
  exact ⟨by linarith only [relation,hn,hm,hx,z], zz,
    by linarith only [relation,hn,hm,hx,z], by linarith only [relation,hn,hm,hx,z]⟩

theorem direction (α γ t η : ℝ) (hη : 0 < η) (test : 0 < α+γ*t)
    (cut : t ≤ -η) (sign : γ < 0 → 0 ≤ α) :
    0 < α + γ * (-η/2) := by
  rcases lt_or_ge γ 0 with neg | nn
  · exact add_pos_of_nonneg_of_pos (sign neg)
      (mul_pos_of_neg_of_neg neg (by linarith only [hη]))
  · exact test.trans_le (add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith only [hη,cut] : t ≤ -η/2) nn) _)

theorem step (G t η h : ℝ) (ht : -η ≤ t) (hh : 0 ≤ h) :
    G-(G+h*t) ≤ η*h := by
  linarith only [mul_le_mul_of_nonneg_left ht hh]

theorem level (s R : ℝ) (hs : 0 < s) :
    (1-R/s)*s+R = s := by
  field_simp
  ring

theorem unilateral (a h j R t : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R*j ≤ (1-t)*a+t*h+R*j := by
  exact le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hh))

theorem sectionBound (s R H G d η x : ℝ) (hs : 0 < s) (hR : 0 ≤ R)
    (upper : H/s ≤ G) (choice : G-d ≤ η*x) :
    -(R*(η*x)) ≤ (1-R/s)*H+R*d-H := by
  have rewrite : (1-R/s)*H+R*d-H = R*(d-H/s) := by
    field_simp
    ring
  rw [rewrite,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [upper,choice]) hR

theorem translated (f g f' g' u v ε : ℝ)
    (clause : u ≤ f ∨ v ≤ g) (left : f-ε ≤ f') (right : g-ε ≤ g') :
    u-ε ≤ f' ∨ v-ε ≤ g' := by
  rcases clause with h | h
  · exact Or.inl (le_trans (sub_le_sub_right h _) left)
  · exact Or.inr (le_trans (sub_le_sub_right h _) right)

theorem gain (x j θ r χ : ℝ) (hx : 0 < x) (hj : x/2 ≤ j)
    (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hχ : 0 ≤ χ) :
    χ*θ*r ≤ (2*θ*r/x*χ)*j := by
  calc
    χ*θ*r = (2*θ*r/x*χ)*(x/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)

theorem area (s R : ℝ) (hs : 0 < s) :
    s^2*(1-(1-R/s)^2) ≤ 2*R*s := by
  have id : s^2*(1-(1-R/s)^2) = 2*R*s-R^2 := by
    field_simp
    ring
  rw [id]
  exact sub_le_self _ (sq_nonneg R)

theorem budget (v t : ℝ) (hv : 1 < v) (ht : 0 < t) :
    5*t < 15*v*t := by
  exact mul_lt_mul_of_pos_right (by linarith only [hv]) ht

theorem excess (z w h c t : ℝ) (ht : 0 ≤ t)
    (strict : z+w-h < c-20*t) :
    2*t-h+z+w-(c-5*t) < 0 := by
  linarith only [strict,ht]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A positive signed moment left after paying for all marked endpoints. -/
theorem residual {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (nn : 0 ≤ᵐ[μ] g) (cap : ∀ᵐ k ∂μ, f k ≤ 1)
    (gap : (∫ k, g k ∂μ) < ∫ k, f k ∂μ) :
    μ {k | 0 < f k ∧ g k < 1} ≠ 0 := by
  intro zero
  have avoid : ∀ᵐ k ∂μ, ¬ (0 < f k ∧ g k < 1) := by
    rw [ae_iff]
    simpa only [not_not] using zero
  have bound : f ≤ᵐ[μ] g := by
    filter_upwards [nn,cap,avoid] with k a b c
    change 0 ≤ g k at a
    rcases le_or_gt (f k) 0 with h | h
    · exact h.trans a
    · exact b.trans (le_of_not_gt (fun u => c ⟨h,u⟩))
  exact (not_lt_of_ge (integral_mono_ae hf hg bound)) gap

#print axioms forced
#print axioms direction
#print axioms step
#print axioms level
#print axioms unilateral
#print axioms sectionBound
#print axioms translated
#print axioms gain
#print axioms area
#print axioms budget
#print axioms excess
#print axioms residual

end OrourkeSofa.EdgeClamp
