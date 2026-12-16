import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

open MeasureTheory

/-- Both capacities use the same sum of the two longitudinal intercepts. -/
def wingCapacity {α : Type*} (left right : α → ℝ) (total shift : ℝ) (v : α) : ℝ :=
  max 0 (max (shift + left v) (total - shift + right v))

theorem wingCapacity_bound_of_endpoints {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (left right : α → ℝ) (total lo hi shift : ℝ)
    (hlo : lo ≤ shift) (hhi : shift ≤ hi)
    (ilo : Integrable (wingCapacity left right total lo) μ)
    (ihi : Integrable (wingCapacity left right total hi) μ)
    (ishift : Integrable (wingCapacity left right total shift) μ) :
    ∫ v, wingCapacity left right total shift v ∂μ ≤
      max (∫ v, wingCapacity left right total lo v ∂μ)
          (∫ v, wingCapacity left right total hi v ∂μ) := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with h | h
  · have hs : shift = lo := le_antisymm (h ▸ hhi) hlo
    subst shift
    exact le_max_left _ _
  · let t := (shift - lo) / (hi - lo)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr h).le
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (by linarith)
    have hshift : shift = (1-t)*lo + t*hi := by
      have heq := div_mul_cancel₀ (shift-lo) (sub_ne_zero.mpr h.ne')
      change t * (hi-lo) = shift-lo at heq
      linarith
    let f := wingCapacity left right total lo
    let g := wingCapacity left right total hi
    let majorant := fun v => (1-t) * f v + t * g v
    have hm : Integrable majorant μ := (ilo.const_mul (1-t)).add (ihi.const_mul t)
    have hpoint : wingCapacity left right total shift ≤ majorant := by
      intro v
      have endpoint (s : ℝ) :
          0 ≤ wingCapacity left right total s v ∧
          s + left v ≤ wingCapacity left right total s v ∧
          total - s + right v ≤ wingCapacity left right total s v := by
        exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
      have weighted {a b : ℝ} (ha : a ≤ f v) (hb : b ≤ g v) :
          (1-t)*a+t*b ≤ majorant v :=
        add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
          (mul_le_mul_of_nonneg_left hb ht)
      apply max_le
      · simpa using weighted (endpoint lo).1 (endpoint hi).1
      · apply max_le
        · have heq : shift + left v = (1-t)*(lo + left v) + t*(hi + left v) := by
            rw [hshift]
            ring
          exact heq.le.trans (weighted (endpoint lo).2.1 (endpoint hi).2.1)
        · have heq : total - shift + right v =
              (1-t)*(total - lo + right v) + t*(total - hi + right v) := by
            rw [hshift]
            ring
          exact heq.le.trans (weighted (endpoint lo).2.2 (endpoint hi).2.2)
    refine (integral_mono ishift hm hpoint).trans ?_
    change (∫ v, (1-t)*f v + t*g v ∂μ) ≤ _
    rw [integral_add (ilo.const_mul (1-t)) (ihi.const_mul t),
      integral_const_mul, integral_const_mul]
    let a := ∫ v, f v ∂μ
    let b := ∫ v, g v ∂μ
    change (1-t)*a+t*b ≤ max a b
    calc
      _ ≤ (1-t)*max a b+t*max a b :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht'))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = max a b := by ring

/-- A wing-pair tail puts each transverse wall-crossing station within
half the diagonal span minus the tail length of the diagonal midpoint. -/
theorem shared_wing_station (lo hi s span u : ℝ)
    (hspan : hi - lo ≤ span) (hlo : lo + u ≤ s) (hhi : s ≤ hi - u) :
    |s - (lo+hi)/2| ≤ span/2-u := by
  apply abs_le.mpr
  constructor <;> linarith

theorem wing_sum_bound (a b left right : ℝ) (ha : a ≤ left) (hb : b ≤ right) :
    a + b ≤ max left right + min a b := by
  calc
    a + b = max a b + min a b := (max_add_min a b).symm
    _ ≤ max left right + min a b := add_le_add (max_le_max ha hb) le_rfl

theorem joint_wing_radial_constants :
    1-(47/50 : ℝ)^2 = 116400/1000000 ∧
    1-(777/1000 : ℝ)^2 = 396271/1000000 ∧
    (777/1000 : ℝ)-(101/1000)*(63/100) > 0 ∧
    4*(777/1000 : ℝ)*(1-77/100)^2 > (1-777/1000)^2*(1+77/100)^2 ∧
    4*(47/50 : ℝ)*(1-93/100)^2 > (1-47/50)^2*(1+93/100)^2 := by
  norm_num

theorem wider_diagonal_pitch_constants :
    (1101/10000 : ℝ)^2 < (111/1000)^2*(1-(1101/10000)^2) ∧
    37*(1101/10000 : ℝ)^2 < 1 := by
  norm_num

/-- The midpoint and half difference in a square share each coordinate budget. -/
theorem core_corner_band (p g D u a b m₁ m₂ z₁ z₂ : ℝ)
    (hp : 0 ≤ p) (h₁ : |m₁| + |z₁| ≤ 1/2) (h₂ : |m₂| + |z₂| ≤ 1/2)
    (h : 2*|g| ≤ 1 + p*(D+2*a*m₁+2*b*m₂-2*u)) :
    |g| + p*(|a| * |z₁| + |b| * |z₂|) ≤ 1/2+p*((D + |a| + |b|)/2-u) := by
  have ha : a*m₁ ≤ |a| * |m₁| := by simpa [abs_mul] using le_abs_self (a*m₁)
  have hb : b*m₂ ≤ |b| * |m₂| := by simpa [abs_mul] using le_abs_self (b*m₂)
  have ha' := mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)
  have hb' := mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)
  have hsum : a*m₁ + b*m₂ + |a| * |z₁| + |b| * |z₂| ≤ (|a| + |b|)/2 := by
    nlinarith only [ha, hb, ha', hb']
  have hscaled := mul_le_mul_of_nonneg_left hsum hp
  nlinarith only [h, hscaled]

/-- The upper endpoint restrictions reverse the sign of the affine span
in the slab width. They give the same corner loss with a lower intercept. -/
theorem core_corner_band_from_below (p g D c u a b m₁ m₂ z₁ z₂ : ℝ)
    (hp : 0 ≤ p) (h₁ : |m₁| + |z₁| ≤ 1/2) (h₂ : |m₂| + |z₂| ≤ 1/2)
    (h : 2*|g| ≤ 1 + p*(4*c-D-2*a*m₁-2*b*m₂-2*u)) :
    |g| + p*(|a| * |z₁| + |b| * |z₂|)
      ≤ 1/2+p*((4*c-D + |a| + |b|)/2-u) := by
  have h' : 2*|g| ≤ 1 + p*((4*c-D)+2*(-a)*m₁+2*(-b)*m₂-2*u) := by
    nlinarith only [h]
  simpa only [abs_neg] using
    core_corner_band p g (4*c-D) u (-a) (-b) m₁ m₂ z₁ z₂ hp h₁ h₂ h'

theorem intercept_range_constants :
    (1151/10000 : ℝ)^2 < (116/1000)^2*(1-(1151/10000)^2) ∧
    (1185/10000 : ℝ)^2 < (1195/10000)^2*(1-(1185/10000)^2) ∧
    (1201/10000 : ℝ)^2 < (121/1000)^2*(1-(1201/10000)^2) ∧
    (5001/10000 : ℝ)+1/6 < 1-(5001/10000)/6 ∧
    37*(1201/10000 : ℝ)^2 < 1 := by
  norm_num

/-- A volume-preserving pairing survives if the two missing sets together
have measure smaller than the pairing's domain. -/
theorem surviving_reflected_pair {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g : α → α) (hg : MeasurePreserving g μ μ)
    (matched missingLeft missingRight : Set α) (hr : MeasurableSet missingRight)
    (h : μ missingLeft + μ missingRight < μ matched) :
    ∃ p ∈ matched, p ∉ missingLeft ∧ g p ∉ missingRight := by
  by_contra absent
  have cover : matched ⊆ missingLeft ∪ g ⁻¹' missingRight := by
    intro p hp
    by_cases hl : p ∈ missingLeft
    · exact Or.inl hl
    · refine Or.inr ?_
      by_contra hright
      exact absent ⟨p, hp, hl, hright⟩
  have total : μ matched ≤ μ missingLeft + μ (g ⁻¹' missingRight) :=
    (measure_mono cover).trans (measure_union_le missingLeft (g ⁻¹' missingRight))
  rw [hg.measure_preimage hr.nullMeasurableSet] at total
  exact (not_lt_of_ge total) h

theorem nested_core_budget (wing core a b large small : ℝ)
    (hw : 0 ≤ wing) (hc : 0 ≤ core)
    (hl : wing < a → large ≤ core) (hs : wing < b → small ≤ core) :
    min large (min (a + small) b) ≤ wing + core := by
  rcases lt_or_ge wing a with h | h
  · exact (min_le_left _ _).trans (by linarith [hl h])
  rcases lt_or_ge wing b with hb | hb
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith [hs hb])
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)

/-- If every translated triple misses an entry, the template has measure
at most the combined measure missing from its three envelopes. -/
theorem translated_triple_budget {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → α) (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (matched lo hi core : Set α) (hhi : MeasurableSet hi) (hcore : MeasurableSet core)
    (h : ∀ p ∈ matched, p ∈ lo ∨ f p ∈ hi ∨ g p ∈ core) :
    μ matched ≤ μ lo + (μ hi + μ core) := by
  have cover : matched ⊆ lo ∪ (f ⁻¹' hi ∪ g ⁻¹' core) := fun p hp => h p hp
  calc
    μ matched ≤ μ (lo ∪ (f ⁻¹' hi ∪ g ⁻¹' core)) := measure_mono cover
    _ ≤ μ lo + μ (f ⁻¹' hi ∪ g ⁻¹' core) := measure_union_le _ _
    _ ≤ μ lo + (μ hi + μ core) := by
      rw [← hf.measure_preimage hhi.nullMeasurableSet, ← hg.measure_preimage hcore.nullMeasurableSet]
      have subadditive : μ (f ⁻¹' hi ∪ g ⁻¹' core) ≤ μ (f ⁻¹' hi) + μ (g ⁻¹' core) :=
        measure_union_le _ _
      exact add_le_add (le_refl (μ lo)) subadditive

/-- If an anchored contraction excludes the image of each surviving source
point, the source and image together miss at least the scaled source measure. -/
theorem scaled_pair_budget {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → α) (ratio : ENNReal) (hratio : ratio ≤ 1)
    (source body missingSource missingTarget : Set α)
    (hscale : μ (f '' (source ∩ body)) = ratio * μ (source ∩ body))
    (hsource : source \ body ⊆ missingSource)
    (himage : f '' (source ∩ body) ⊆ missingTarget) :
    ratio * μ source ≤ μ missingSource + μ missingTarget := by
  have hcover : source ⊆ (source \ body) ∪ (source ∩ body) := by
    intro p hp
    by_cases h : p ∈ body
    · exact Or.inr ⟨hp, h⟩
    · exact Or.inl ⟨hp, h⟩
  have hsplit : μ source ≤ μ (source \ body) + μ (source ∩ body) :=
    (measure_mono hcover).trans (measure_union_le _ _)
  have hmissing : ratio * μ (source \ body) ≤ μ missingSource := by
    calc
      _ ≤ 1 * μ (source \ body) := mul_le_mul_left hratio _
      _ ≤ μ missingSource := by simpa using measure_mono hsource
  calc
    _ ≤ ratio * (μ (source \ body) + μ (source ∩ body)) := mul_le_mul_right hsplit _
    _ = ratio * μ (source \ body) + μ (f '' (source ∩ body)) := by rw [mul_add, hscale]
    _ ≤ _ := add_le_add hmissing (measure_mono himage)

#print axioms wingCapacity_bound_of_endpoints
#print axioms shared_wing_station
#print axioms wing_sum_bound
#print axioms joint_wing_radial_constants
#print axioms wider_diagonal_pitch_constants
#print axioms core_corner_band
#print axioms core_corner_band_from_below
#print axioms intercept_range_constants
#print axioms surviving_reflected_pair
#print axioms nested_core_budget
#print axioms translated_triple_budget
#print axioms scaled_pair_budget

end OrourkeSofa
