import RemoteExposure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Convex level profiles for the meeting comparison

Use m = kt/2 as the variable. For a = κ/k ≥ 1, the width in (7)
minus the opening in (11) is convex up to the last possible level.
This difference needs a separate proof before applying a trapezoid
to the accumulated vertical projections in (15).
-/

namespace OrourkeSofa.Profile
open Set Exposure
noncomputable section

def root (m : ℝ) := Real.sqrt (m^2-1)
def span (a m : ℝ) := Real.sqrt 2 + a/2*(m/root m-3*m)
def slope (m : ℝ) := -(1+1/root m)/m^2
def curvature (m : ℝ) := 2*(1+1/root m)/m^3 + 1/(m*root m^3)
def spanSlope (a m : ℝ) := a/2*(-1/root m^3-3)
def spanCurvature (a m : ℝ) := 3*a*m/(2*root m^5)
def levels := Ioc (1 : ℝ) (Real.sqrt 2)

theorem root_data {m : ℝ} (hm : 1 < m) :
    0 < root m ∧ (root m)^2 = m^2-1 ∧ HasDerivAt root (m/root m) m := by
  have h : 0 < m^2-1 := by nlinarith
  refine ⟨Real.sqrt_pos.2 h, Real.sq_sqrt h.le, ?_⟩
  refine ((((hasDerivAt_id' m).pow 2).sub_const 1).sqrt h.ne').congr_deriv ?_
  simp [root]
  ring

theorem opening_derivatives {m : ℝ} (hm : 1 < m) :
    HasDerivAt phi (slope m) m ∧ HasDerivAt slope (curvature m) m := by
  have hp : 0 < m := by linarith
  obtain ⟨hr,eq,dr⟩ := root_data hm
  have one := hasDerivAt_const m (1 : ℝ)
  constructor
  · refine ((dr.const_sub 1).div (hasDerivAt_id' m) hp.ne').congr_deriv ?_
    unfold slope
    field_simp
    linarith
  · refine ((((one.div dr hr.ne').const_add 1).neg).div
        ((hasDerivAt_id' m).pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv ?_
    unfold curvature
    simp only [Pi.neg_apply, Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring

theorem span_derivatives {m : ℝ} (hm : 1 < m) (a : ℝ) :
    HasDerivAt (span a) (spanSlope a m) m ∧
    HasDerivAt (spanSlope a) (spanCurvature a m) m := by
  obtain ⟨hr,eq,dr⟩ := root_data hm
  have h := hasDerivAt_id' m
  constructor
  · refine ((((h.div dr hr.ne').sub (h.const_mul 3)).const_mul (a/2)).const_add
        (Real.sqrt 2)).congr_deriv ?_
    unfold spanSlope
    field_simp
    linarith only [congrArg (fun z => a*z) eq]
  · refine ((((hasDerivAt_const m (-1 : ℝ)).div (dr.pow 3)
        (pow_ne_zero 3 hr.ne')).sub_const 3).const_mul (a/2)).congr_deriv ?_
    unfold spanCurvature
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring

theorem curvature_order {a m : ℝ} (ha : 1 ≤ a) (hm : m ∈ levels) :
    curvature m ≤ spanCurvature a m := by
  obtain ⟨hr,eq,_⟩ := root_data hm.1
  have hp : 0 < m := lt_trans zero_lt_one hm.1
  have sq : m^2 ≤ 2 := (Real.le_sqrt hp.le (by norm_num)).mp hm.2
  have h : root m ≤ 1 := by nlinarith
  have rhs : 0 ≤ (1-root m)*(3*(1+root m)*(1+root m^2)+
      4*root m^2*(1+root m+root m^2)) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  have lhs := mul_nonneg (sub_nonneg.mpr ha) (pow_nonneg hp.le 4)
  unfold curvature spanCurvature
  field_simp
  nlinarith only [rhs,lhs,congrArg (fun z => z^2) eq,
    congrArg (fun z => root m^2*z) eq,eq]

private theorem at_end : Real.sqrt 2 ∈ levels := by
  exact ⟨(Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).2 (by norm_num),le_rfl⟩

private theorem shapes {f g h : ℝ → ℝ}
    (first : ∀ x ∈ levels, HasDerivAt f (g x) x)
    (second : ∀ x ∈ levels, HasDerivAt g (h x) x)
    (curved : ∀ x ∈ levels, 0 ≤ h x)
    (last : g (Real.sqrt 2) ≤ 0) :
    ConvexOn ℝ levels f ∧ AntitoneOn f levels := by
  have cs : Convex ℝ levels := convex_Ioc _ _
  have cf : ContinuousOn f levels := fun x hx => (first x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g levels := fun x hx => (second x hx).continuousAt.continuousWithinAt
  have mg := monotoneOn_of_hasDerivWithinAt_nonneg cs cg
    (fun x hx => (second x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => curved x (interior_subset hx))
  exact ⟨convexOn_of_hasDerivWithinAt2_nonneg cs cf
    (fun x hx => (first x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (second x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => curved x (interior_subset hx)),
    antitoneOn_of_hasDerivWithinAt_nonpos cs cf
      (fun x hx => (first x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (mg (interior_subset hx) at_end (interior_subset hx).2).trans last)⟩

theorem opening_shape : ConvexOn ℝ levels phi ∧ AntitoneOn phi levels := by
  refine shapes (g := slope) (h := curvature)
    (fun _ hx => (opening_derivatives hx.1).1)
    (fun _ hx => (opening_derivatives hx.1).2) ?_ ?_
  · intro x hx
    have hp := lt_trans zero_lt_one hx.1
    have hr := (root_data hx.1).1
    unfold curvature
    positivity
  · have hr := (root_data at_end.1).1
    unfold slope
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem residual_shape {a : ℝ} (ha : 1 ≤ a) :
    ConvexOn ℝ levels (span a - phi) ∧ AntitoneOn (span a - phi) levels := by
  refine shapes (g := spanSlope a - slope) (h := spanCurvature a - curvature)
    (fun _ hx => (span_derivatives hx.1 a).1.sub (opening_derivatives hx.1).1)
    (fun _ hx => (span_derivatives hx.1 a).2.sub (opening_derivatives hx.1).2)
    (fun _ hx => sub_nonneg.mpr (curvature_order ha hx)) ?_
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : root (Real.sqrt 2) = 1 := by norm_num [root,sq]
  simp only [Pi.sub_apply,spanSlope,slope,hr,sq]
  norm_num
  linarith

/-- Truncate at the largest possible m, then take the positive part.
The value at this endpoint is zero for both profiles. -/
def clipped (f : ℝ → ℝ) (m : ℝ) := max 0 (f (min m (Real.sqrt 2)))

theorem clipped_shape {f : ℝ → ℝ}
    (hf : ConvexOn ℝ levels f ∧ AntitoneOn f levels) :
    ConvexOn ℝ (Ioi 1) (clipped f) ∧ AntitoneOn (clipped f) (Ioi 1) := by
  let g : ℝ → ℝ := fun m => min m (Real.sqrt 2)
  have cs : Convex ℝ (Ioi (1 : ℝ)) := convex_Ioi _
  have cap : ∀ x ∈ Ioi (1 : ℝ), g x ∈ levels := fun x hx =>
    ⟨lt_min hx at_end.1, min_le_right _ _⟩
  have im : g '' Ioi 1 = levels := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact cap y hy
    · intro hx
      exact ⟨x,hx.1,min_eq_left hx.2⟩
  have con : ConcaveOn ℝ (Ioi 1) g :=
    (concaveOn_id cs).inf (concaveOn_const (Real.sqrt 2) cs)
  have first : ConvexOn ℝ (g '' Ioi 1) f := im.symm ▸ hf.1
  have second : AntitoneOn f (g '' Ioi 1) := im.symm ▸ hf.2
  exact ⟨(convexOn_const 0 cs).sup (first.comp_concaveOn con second),
    fun x hx y hy h => max_le_max (le_refl 0)
      (hf.2 (cap x hx) (cap y hy) (min_le_min h le_rfl))⟩

/-- The bound h is the transverse width as a function of m.
This includes the interval straddling the last nonempty level. -/
theorem band_convex {a G H : ℝ} (ha : 1 ≤ a) (hG : 0 ≤ G) (hH : 0 ≤ H)
    {h : ℝ → ℝ} (hc : ConvexOn ℝ (Ioi 1) h) (hd : AntitoneOn h (Ioi 1))
    (hn : ∀ m ∈ Ioi 1, 0 ≤ h m) :
    ConvexOn ℝ (Ioi 1) (fun m =>
      clipped phi m*h m + (G*(clipped (span a - phi) m*clipped phi m) +
        H*(clipped (span a - phi) m*clipped (span a - phi) m))) := by
  obtain ⟨pc,pd⟩ := clipped_shape opening_shape
  obtain ⟨dc,dd⟩ := clipped_shape (residual_shape ha)
  have pos (f : ℝ → ℝ) (m : ℝ) : 0 ≤ clipped f m := le_max_left _ _
  have u := pc.mul hc (fun x _ => pos _ x) (fun x hx => hn x hx) (pd.monovaryOn hd)
  have v := dc.mul pc (fun x _ => pos _ x) (fun x _ => pos _ x) (dd.monovaryOn pd)
  have w := dc.mul dc (fun x _ => pos _ x) (fun x _ => pos _ x) (dd.monovaryOn dd)
  exact u.add ((v.smul hG).add (w.smul hH))

/-- In the normalized additional slab, ρ = q/(κλ) and
κg ≤ q₀/λ₀. The slope of the intercept need only be bounded by q. -/
theorem intercept {q l q₀ l₀ κ ρ g : ℝ}
    (hq : 0 ≤ q) (hl : 0 < l) (hl₀ : 0 < l₀) (hk : κ ≤ 1)
    (unit : l^2+q^2=1) (unit₀ : l₀^2+q₀^2=1)
    (actual : κ*ρ = q/l) (floor : κ*g ≤ q₀/l₀) (le : g ≤ ρ) :
    1/l ≤ 1/l₀+q*(ρ-g) := by
  have cauchy : l*l₀+q*q₀ ≤ 1 := by nlinarith [sq_nonneg (l-l₀),sq_nonneg (q-q₀)]
  have low : l+q*(q₀/l₀) ≤ 1/l₀ := by
    field_simp
    linarith
  have exact₁ : 1/l = l+q*(q/l) := by
    field_simp
    linarith
  have comp : q/l-q₀/l₀ ≤ ρ-g := by
    rw [← actual]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr le)]
  linarith [mul_le_mul_of_nonneg_left comp hq]

private theorem change_gradient (N U ρ g : ℝ) :
    |N+g*U| ≤ |N+ρ*U|+|g-ρ| * |U| := by
  rw [← abs_mul]
  exact le_trans (le_of_eq (congrArg (fun x : ℝ => |x|)
    (show N+g*U = N+ρ*U+(g-ρ)*U by ring))) (abs_add_le _ _)

/-- A lower gradient g on a high level. The additional error is
bounded by the positive part of a single affine expression. -/
theorem high_gradient {N U ρ g A A₀ Q D R : ℝ}
    (le : g ≤ ρ) (loss : |U| ≤ D) (bound : A ≤ A₀+Q*(ρ-g))
    (slab : |N+ρ*U| ≤ A+ρ*R) :
    |N+g*U| ≤ A₀+g*R+(ρ-g)*max 0 (R+D+Q) := by
  have step := change_gradient N U ρ g
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr le)] at step
  linarith only [step,slab,bound,mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_left (le_max_right 0 (R+D+Q)) (sub_nonneg.mpr le)]

theorem low_gradient {N U ρ g A A₁ D R : ℝ}
    (le : ρ ≤ g) (loss : |U| ≤ D) (bound : A ≤ A₁) (room : D ≤ R)
    (slab : |N+ρ*U| ≤ A+ρ*R) :
    |N+g*U| ≤ A₁+g*R := by
  have step := change_gradient N U ρ g
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at step
  linarith only [step,slab,bound,mul_le_mul_of_nonneg_left (loss.trans room) (sub_nonneg.mpr le)]

theorem remove_sign {N U g A D : ℝ} (hg : 0 ≤ g) (loss : |U| ≤ D)
    (slab : |N+g*U| ≤ A) : |N| ≤ A+g*D := by
  have step := change_gradient N U g 0
  rw [zero_mul,add_zero,zero_sub,abs_neg,abs_of_nonneg hg] at step
  linarith [mul_le_mul_of_nonneg_left loss hg]

#print axioms intercept
#print axioms high_gradient
#print axioms low_gradient
#print axioms remove_sign
#print axioms clipped_shape
#print axioms band_convex
#print axioms opening_shape
#print axioms residual_shape
#print axioms root_data
#print axioms opening_derivatives
#print axioms span_derivatives
#print axioms curvature_order

end
end OrourkeSofa.Profile
