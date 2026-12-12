module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Support-width bounds for material sections

This module records the exact bridge from the support function of one fixed
material body to the length of its longitudinal sections.  The bridge is
independent of corridor translations.  It does not identify support values
with translated wall cutoffs; those require a separate geometric argument.
-/

@[expose] public section

namespace O'Rourke.RemoteTurns.SupportWidth

abbrev MaterialPoint := ℝ × (ℝ × ℝ)
abbrev Slope := ℝ × ℝ

def score (q : Slope) (x : MaterialPoint) : ℝ :=
  x.1 + q.1 * x.2.1 + q.2 * x.2.2

def blend (θ : ℝ) (q r : Slope) : Slope :=
  (θ * q.1 + (1 - θ) * r.1, θ * q.2 + (1 - θ) * r.2)

noncomputable def upperSupport (B : Set MaterialPoint) (q : Slope) : ℝ :=
  sSup (score q '' B)

noncomputable def lowerSupport (B : Set MaterialPoint) (q : Slope) : ℝ :=
  sInf (score q '' B)

noncomputable def supportWidth (B : Set MaterialPoint) (q : Slope) : ℝ :=
  upperSupport B q - lowerSupport B q

theorem score_blend (θ : ℝ) (q r : Slope) (x : MaterialPoint) :
    score (blend θ q r) x = θ * score q x + (1 - θ) * score r x := by
  simp [score, blend]
  ring

theorem upperSupport_blend_le
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (hBdd : ∀ q, BddAbove (score q '' B))
    (θ : ℝ) (q r : Slope) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    upperSupport B (blend θ q r) ≤
      θ * upperSupport B q + (1 - θ) * upperSupport B r := by
  apply csSup_le (hB.image (score (blend θ q r)))
  rintro _ ⟨x, hx, rfl⟩
  rw [score_blend]
  have hq : score q x ≤ upperSupport B q :=
    le_csSup (hBdd q) (Set.mem_image_of_mem (score q) hx)
  have hr : score r x ≤ upperSupport B r :=
    le_csSup (hBdd r) (Set.mem_image_of_mem (score r) hx)
  exact add_le_add
    (mul_le_mul_of_nonneg_left hq hθ)
    (mul_le_mul_of_nonneg_left hr (by linarith))

theorem lowerSupport_blend_ge
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (hBdd : ∀ q, BddBelow (score q '' B))
    (θ : ℝ) (q r : Slope) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * lowerSupport B q + (1 - θ) * lowerSupport B r ≤
      lowerSupport B (blend θ q r) := by
  apply le_csInf (hB.image (score (blend θ q r)))
  rintro _ ⟨x, hx, rfl⟩
  rw [score_blend]
  have hq : lowerSupport B q ≤ score q x :=
    csInf_le (hBdd q) (Set.mem_image_of_mem (score q) hx)
  have hr : lowerSupport B r ≤ score r x :=
    csInf_le (hBdd r) (Set.mem_image_of_mem (score r) hx)
  exact add_le_add
    (mul_le_mul_of_nonneg_left hq hθ)
    (mul_le_mul_of_nonneg_left hr (by linarith))

/-- The width of a fixed body's support is convex in the transverse slope. -/
theorem supportWidth_blend_le
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (hUpper : ∀ q, BddAbove (score q '' B))
    (hLower : ∀ q, BddBelow (score q '' B))
    (θ : ℝ) (q r : Slope) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    supportWidth B (blend θ q r) ≤
      θ * supportWidth B q + (1 - θ) * supportWidth B r := by
  have hu := upperSupport_blend_le B hB hUpper θ q r hθ hθ1
  have hl := lowerSupport_blend_ge B hB hLower θ q r hθ hθ1
  unfold supportWidth at *
  linarith

/-- A material point in a fiber lies below every support plane of the body. -/
theorem point_le_upper_support
    (B : Set MaterialPoint)
    (q : Slope) (hBdd : BddAbove (score q '' B))
    {x : MaterialPoint} (hx : x ∈ B) :
    score q x ≤ upperSupport B q := by
  exact le_csSup hBdd (Set.mem_image_of_mem (score q) hx)

/-- A material point in a fiber lies above every lower support value. -/
theorem lower_support_le_point
    (B : Set MaterialPoint)
    (q : Slope) (hBdd : BddBelow (score q '' B))
    {x : MaterialPoint} (hx : x ∈ B) :
    lowerSupport B q ≤ score q x := by
  exact csInf_le hBdd (Set.mem_image_of_mem (score q) hx)

/-- A translated upper wall bounds the body's support value by its wall
intercept. Equality is not assumed: it requires an actual contact point. -/
theorem upperSupport_le_wall_intercept
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (q : Slope) (c : ℝ)
    (hWall : ∀ x ∈ B, score q x ≤ c) :
    upperSupport B q ≤ c := by
  apply csSup_le (hB.image (score q))
  rintro _ ⟨x, hx, rfl⟩
  exact hWall x hx

/-- A translated lower wall bounds the body's lower support value from
below. -/
theorem lowerSupport_ge_wall_intercept
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (q : Slope) (c : ℝ)
    (hWall : ∀ x ∈ B, c ≤ score q x) :
    c ≤ lowerSupport B q := by
  apply le_csInf (hB.image (score q))
  rintro _ ⟨x, hx, rfl⟩
  exact hWall x hx

/-- The unused distance from an upper wall to the body's support plane. -/
noncomputable def upperContactGap
    (B : Set MaterialPoint) (q : Slope) (c : ℝ) : ℝ :=
  c - upperSupport B q

/-- The unused distance from the body's lower support plane to a lower wall. -/
noncomputable def lowerContactGap
    (B : Set MaterialPoint) (q : Slope) (d : ℝ) : ℝ :=
  lowerSupport B q - d

/-- For two possibly different wall slopes, the wall envelope exceeds the
fixed-body two-support envelope by exactly the two contact gaps. -/
theorem two_slope_wall_envelope_decomposition
    (B : Set MaterialPoint) (q r : Slope) (c d vx vy : ℝ) :
    c - d + (r.1 - q.1) * vx + (r.2 - q.2) * vy =
      upperSupport B q - lowerSupport B r +
        (r.1 - q.1) * vx + (r.2 - q.2) * vy +
        upperContactGap B q c + lowerContactGap B r d := by
  simp [upperContactGap, lowerContactGap]
  ring

/-- Feasible upper and lower walls make the two-slope contact gaps
nonnegative, even when their normals differ. -/
theorem two_slope_wall_contact_gaps_nonneg
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (q r : Slope) (c d : ℝ)
    (hUpper : ∀ x ∈ B, score q x ≤ c)
    (hLower : ∀ x ∈ B, d ≤ score r x) :
    0 ≤ upperContactGap B q c ∧ 0 ≤ lowerContactGap B r d := by
  constructor
  · unfold upperContactGap
    exact sub_nonneg.mpr (upperSupport_le_wall_intercept B hB q c hUpper)
  · unfold lowerContactGap
    exact sub_nonneg.mpr (lowerSupport_ge_wall_intercept B hB r d hLower)

/-- Across parallel walls, their total contact gap is exactly the wall width
minus the body's support width. This identity does not assume wall contact. -/
theorem parallel_wall_contact_gaps_eq
    (B : Set MaterialPoint) (q : Slope) (c d : ℝ) :
    upperContactGap B q c + lowerContactGap B q d =
      (c - d) - supportWidth B q := by
  simp [upperContactGap, lowerContactGap, supportWidth]
  ring

/-- Feasible upper and lower walls make both contact gaps nonnegative. -/
theorem parallel_wall_contact_gaps_nonneg
    (B : Set MaterialPoint) (hB : B.Nonempty)
    (q : Slope) (c d : ℝ)
    (hUpper : ∀ x ∈ B, score q x ≤ c)
    (hLower : ∀ x ∈ B, d ≤ score q x) :
    0 ≤ upperContactGap B q c ∧ 0 ≤ lowerContactGap B q d := by
  constructor
  · unfold upperContactGap
    exact sub_nonneg.mpr (upperSupport_le_wall_intercept B hB q c hUpper)
  · unfold lowerContactGap
    exact sub_nonneg.mpr (lowerSupport_ge_wall_intercept B hB q d hLower)

/-- If both walls contain the body and its support width is at least `V`,
the sum of the two contact gaps is at most wall width minus `V`. -/
theorem parallel_wall_contact_gaps_le
    (B : Set MaterialPoint) (q : Slope) (c d V : ℝ)
    (hVolumeWidth : V ≤ supportWidth B q) :
    upperContactGap B q c + lowerContactGap B q d ≤ c - d - V := by
  rw [parallel_wall_contact_gaps_eq]
  linarith

/-- The volume-width step is sharp exactly when volume equals support width. -/
theorem parallel_wall_contact_gaps_upper_bound_eq_iff
    (B : Set MaterialPoint) (q : Slope) (c d V : ℝ) :
    upperContactGap B q c + lowerContactGap B q d = c - d - V ↔
      supportWidth B q = V := by
  rw [parallel_wall_contact_gaps_eq]
  constructor <;> intro h <;> linarith

/-- Exact two-slope envelope for the span between two points on one material
fiber. It remains valid for disconnected fibers because it only compares
their extreme points. -/
theorem same_fiber_span_le_two_supports
    (B : Set MaterialPoint)
    (hUpper : ∀ q, BddAbove (score q '' B))
    (hLower : ∀ q, BddBelow (score q '' B))
    (q r : Slope) {x y : MaterialPoint}
    (hx : x ∈ B) (hy : y ∈ B) (hfiber : x.2 = y.2) :
    x.1 - y.1 ≤ upperSupport B q - lowerSupport B r +
      (r.1 - q.1) * x.2.1 + (r.2 - q.2) * x.2.2 := by
  have hxUpper := point_le_upper_support B q (hUpper q) hx
  have hyLower := lower_support_le_point B r (hLower r) hy
  have hfiber1 : x.2.1 = y.2.1 := congrArg Prod.fst hfiber
  have hfiber2 : x.2.2 = y.2.2 := congrArg Prod.snd hfiber
  simp only [score] at hxUpper hyLower
  rw [← hfiber1, ← hfiber2] at hyLower
  nlinarith [hxUpper, hyLower]

/-- With one common slope, every longitudinal fiber span is bounded by the
body's global width in that sheared direction. -/
theorem same_fiber_span_le_supportWidth
    (B : Set MaterialPoint)
    (hUpper : ∀ q, BddAbove (score q '' B))
    (hLower : ∀ q, BddBelow (score q '' B))
    (q : Slope) {x y : MaterialPoint}
    (hx : x ∈ B) (hy : y ∈ B) (hfiber : x.2 = y.2) :
    x.1 - y.1 ≤ supportWidth B q := by
  have h := same_fiber_span_le_two_supports B hUpper hLower q q hx hy hfiber
  have hfiber1 : x.2.1 = y.2.1 := congrArg Prod.fst hfiber
  have hfiber2 : x.2.2 = y.2.2 := congrArg Prod.snd hfiber
  unfold supportWidth
  simp only [hfiber1, hfiber2] at h
  linarith

/-- The zero-roll planar endpoint-gradient magnitude is
tan α + cot α; it has its unique minimum at the diagonal yaw. -/
theorem reciprocal_slope_identity (t : ℝ) (ht : t ≠ 0) :
    t + 1 / t = 2 + (t - 1) ^ 2 / t := by
  field_simp [ht]
  ring

theorem reciprocal_slope_ge_two (t : ℝ) (ht : 0 < t) :
    2 ≤ t + 1 / t := by
  rw [reciprocal_slope_identity t (ne_of_gt ht)]
  have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
  have hdiv : 0 ≤ (t - 1) ^ 2 / t := div_nonneg hsq ht.le
  linarith

theorem reciprocal_slope_gt_two_of_ne_one
    (t : ℝ) (ht : 0 < t) (hne : t ≠ 1) :
    2 < t + 1 / t := by
  rw [reciprocal_slope_identity t (ne_of_gt ht)]
  have hsq : 0 < (t - 1) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hdiv : 0 < (t - 1) ^ 2 / t := div_pos hsq ht
  linarith

/-- No strict two-point convex interpolation along the constant-roll
zero-pitch slope ray can recover its unique diagonal minimum from other yaws. -/
theorem off_diagonal_reciprocal_blend_gt_two
    (t u θ : ℝ)
    (ht : 0 < t) (hu : 0 < u)
    (htne : t ≠ 1) (hune : u ≠ 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    2 < θ * (t + 1 / t) + (1 - θ) * (u + 1 / u) := by
  have ht' := reciprocal_slope_gt_two_of_ne_one t ht htne
  have hu' := reciprocal_slope_gt_two_of_ne_one u hu hune
  have hθ' := mul_lt_mul_of_pos_left ht' hθ
  have hθ1' := mul_lt_mul_of_pos_left hu' (sub_pos.mpr hθ1)
  have hsum := add_lt_add hθ' hθ1'
  nlinarith

end O'Rourke.RemoteTurns.SupportWidth
