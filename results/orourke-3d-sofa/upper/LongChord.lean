import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OrourkeSofa

private noncomputable def nearAxis (z : ℝ) := 49/20-(49/40)*z
private noncomputable def farAxis (z : ℝ) := 49/20+(49/40)*z
private noncomputable def nearDirection (z : ℝ) := 2301/4802+(7/20)*z
private noncomputable def farDirection (z : ℝ) := 2301/4802-(7/20)*z
private noncomputable def radiusSquared (z : ℝ) := (931/1000)^2*(1-z^2)

private def determinant (c p r : ℝ) := ((c^2+r)*p+1-r)^2-4*c^2*p

-- Positive Bernstein coefficients give bounds on each full interval.

private theorem nearAxisProduct (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/5 ≤ nearAxis t ^ 2 * nearDirection t - 1 := by
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h :
      nearAxis t ^ 2 * nearDirection t - 1 - 1/5 =
      (1341/800 : ℝ) * (1-t)^3 +
      (34027/8000 : ℝ) * t * (1-t)^2 +
      (33539/16000 : ℝ) * t^2 * (1-t) +
      (1417/32000 : ℝ) * t^3 := by
    simp only [nearAxis, nearDirection]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

private theorem nearDeterminantFirst (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/200 ≤ determinant (nearAxis (t/2)) (nearDirection (t/2)) (radiusSquared (t/2)) := by
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h :
      determinant (nearAxis (t/2)) (nearDirection (t/2)) (radiusSquared (t/2)) - 1/200 =
      (877554430321/4000000000000 : ℝ) * (1-t)^6 +
      (50021488671713/40000000000000 : ℝ) * t * (1-t)^5 +
      (4489875685847329/1600000000000000 : ℝ) * t^2 * (1-t)^4 +
      (1257687207062639/400000000000000 : ℝ) * t^3 * (1-t)^3 +
      (1480939536327321/800000000000000 : ℝ) * t^4 * (1-t)^2 +
      (218051638603263/400000000000000 : ℝ) * t^5 * (1-t) +
      (102268861086401/1600000000000000 : ℝ) * t^6 := by
    simp only [determinant, nearAxis, nearDirection, radiusSquared]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

private theorem nearDeterminantSecond (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/200 ≤ determinant (nearAxis ((1+t)/2)) (nearDirection ((1+t)/2)) (radiusSquared ((1+t)/2)) := by
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h :
      determinant (nearAxis ((1+t)/2)) (nearDirection ((1+t)/2)) (radiusSquared ((1+t)/2)) - 1/200 =
      (102268861086401/1600000000000000 : ℝ) * (1-t)^6 +
      (4437747232797/20000000000000 : ℝ) * t * (1-t)^5 +
      (187972596854091/800000000000000 : ℝ) * t^2 * (1-t)^4 +
      (6951967514433/80000000000000 : ℝ) * t^3 * (1-t)^3 +
      (158482767747481/1600000000000000 : ℝ) * t^4 * (1-t)^2 +
      (91553823203/640000000000 : ℝ) * t^5 * (1-t) +
      (55985489/1024000000 : ℝ) * t^6 := by
    simp only [determinant, nearAxis, nearDirection, radiusSquared]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

private theorem farAxisProduct (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/5 ≤ farAxis t ^ 2 * farDirection t - 1 := by
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h :
      farAxis t ^ 2 * farDirection t - 1 - 1/5 =
      (1341/800 : ℝ) * (1-t)^3 +
      (46433/8000 : ℝ) * t * (1-t)^2 +
      (83163/16000 : ℝ) * t^2 * (1-t) +
      (17427/32000 : ℝ) * t^3 := by
    simp only [farAxis, farDirection]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

private theorem farDeterminant (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1/200 ≤ determinant (farAxis t) (farDirection t) (radiusSquared t) := by
  have hu : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h :
      determinant (farAxis t) (farDirection t) (radiusSquared t) - 1/200 =
      (877554430321/4000000000000 : ℝ) * (1-t)^6 +
      (28958410057177/20000000000000 : ℝ) * t * (1-t)^5 +
      (1330413893666929/400000000000000 : ℝ) * t^2 * (1-t)^4 +
      (291567550479359/100000000000000 : ℝ) * t^3 * (1-t)^3 +
      (127074437307813/200000000000000 : ℝ) * t^4 * (1-t)^2 +
      (25392070863/80000000000 : ℝ) * t^5 * (1-t) +
      (562605929/1024000000 : ℝ) * t^6 := by
    simp only [determinant, farAxis, farDirection, radiusSquared]
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity


private theorem nearDeterminant (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    1/200 ≤ determinant (nearAxis z) (nearDirection z) (radiusSquared z) := by
  by_cases h : z ≤ 1/2
  · have h' := nearDeterminantFirst (2*z) (by linarith) (by linarith)
    have e : (2*z)/2=z := by ring
    simpa only [e] using h'
  · have h' := nearDeterminantSecond (2*z-1) (by linarith) (by linarith)
    have e : (1+(2*z-1))/2=z := by ring
    simpa only [e] using h'

private theorem reach_of_polynomials (c p r : ℝ) (hc : 0 < c)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hprod : 1 < c^2*p) (hdet : 0 < determinant c p r) :
    1 + Real.sqrt r * Real.sqrt (1-p) < c * Real.sqrt p := by
  have hv : (c*Real.sqrt p)^2=c^2*p := by rw [mul_pow, Real.sq_sqrt hp]
  have hleft : 1 < c*Real.sqrt p :=
    (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg hc.le (Real.sqrt_nonneg p))).mp (by rw [hv]; simpa using hprod)
  have hU : 0 ≤ (c^2+r)*p+1-r := by
    nlinarith only [hr', hprod, mul_nonneg hr hp]
  have hW : 0 ≤ 2*c*Real.sqrt p := by positivity
  have hWsq : (2*c*Real.sqrt p)^2=4*c^2*p := by
    calc
      _ = 4*(c*Real.sqrt p)^2 := by ring
      _ = _ := by rw [hv]; ring
  rw [determinant, ← hWsq] at hdet
  have hcomp := (sq_lt_sq₀ hW hU).mp (sub_pos.mp hdet)
  have hright : (Real.sqrt r*Real.sqrt (1-p))^2=r*(1-p) := by
    rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt (sub_nonneg.mpr hp')]
  have hgap : Real.sqrt r*Real.sqrt (1-p) < c*Real.sqrt p-1 :=
    (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg _))
      (sub_nonneg.mpr hleft.le)).mp (by
      rw [hright]
      calc
        _ < c^2*p+1-2*c*Real.sqrt p := by nlinarith only [hcomp]
        _ = _ := by rw [← hv]; ring)
  linarith only [hgap]

/-- A single algebraic choice of the squared yaw reaches works on the
whole rim of the stronger ellipse at chord length 49/10. -/
theorem long_chord_ellipse_rim_reaches (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let p := 2301/4802+(7/20)*z
    let q := 2301/4802-(7/20)*z
    let s := (931/1000)^2*(1-z^2)
    p+q=1-(10/49)^2 ∧ 0 < p ∧ 0 < q ∧
      1+Real.sqrt s*Real.sqrt (1-p) < (49/20-(49/40)*z)*Real.sqrt p ∧
      1+Real.sqrt s*Real.sqrt (1-q) < (49/20+(49/40)*z)*Real.sqrt q := by
  change nearDirection z+farDirection z=1-(10/49)^2 ∧
    0 < nearDirection z ∧ 0 < farDirection z ∧
    1+Real.sqrt (radiusSquared z)*Real.sqrt (1-nearDirection z) <
      nearAxis z*Real.sqrt (nearDirection z) ∧
    1+Real.sqrt (radiusSquared z)*Real.sqrt (1-farDirection z) <
      farAxis z*Real.sqrt (farDirection z)
  have hp : 0 < nearDirection z := by unfold nearDirection; linarith
  have hq : 0 < farDirection z := by unfold farDirection; linarith
  have hr2 : z^2 ≤ 1 := by
    have h := (sq_le_sq₀ hz (by norm_num : (0 : ℝ) ≤ 1)).mpr hz'
    simpa using h
  have hr2' : 0 ≤ z^2 := sq_nonneg z
  have hS : 0 ≤ radiusSquared z := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr2)
  have hS' : radiusSquared z ≤ 2 := by unfold radiusSquared; nlinarith only [hr2']
  refine ⟨?_,hp,hq,?_,?_⟩
  · unfold nearDirection farDirection
    ring
  · apply reach_of_polynomials _ _ _ (by unfold nearAxis; linarith) hp.le
      (by unfold nearDirection; linarith) hS hS'
    · linarith only [nearAxisProduct z hz hz']
    · linarith only [nearDeterminant z hz hz']
  · apply reach_of_polynomials _ _ _ (by unfold farAxis; linarith) hq.le
      (by unfold farDirection; linarith) hS hS'
    · linarith only [farAxisProduct z hz hz']
    · linarith only [farDeterminant z hz hz']

private noncomputable def profileRadius : Fin 5 → ℝ
  | ⟨0, _⟩ => 24/25
  | ⟨1, _⟩ => 37/40
  | ⟨2, _⟩ => 41/50
  | ⟨3, _⟩ => 31/50
  | _ => 27/100

theorem long_chord_profile_node_reaches (i : Fin 5) :
    let z : ℝ := ((i : ℕ) : ℝ)/4
    let r := profileRadius i
    1+Real.sqrt (r^2)*Real.sqrt (1-nearDirection z) < nearAxis z*Real.sqrt (nearDirection z) ∧
    1+Real.sqrt (r^2)*Real.sqrt (1-farDirection z) < farAxis z*Real.sqrt (farDirection z) := by
  let z : ℝ := ((i : ℕ) : ℝ)/4
  let r := profileRadius i
  change 1+Real.sqrt (r^2)*Real.sqrt (1-nearDirection z) < nearAxis z*Real.sqrt (nearDirection z) ∧
    1+Real.sqrt (r^2)*Real.sqrt (1-farDirection z) < farAxis z*Real.sqrt (farDirection z)
  have hr : r^2 ≤ 2 := by fin_cases i <;> norm_num [r, profileRadius]
  constructor
  · apply reach_of_polynomials _ _ _ ?_ ?_ ?_ (sq_nonneg r) hr <;>
      fin_cases i <;> norm_num [z, r, profileRadius, nearAxis, nearDirection, determinant]
  · apply reach_of_polynomials _ _ _ ?_ ?_ ?_ (sq_nonneg r) hr <;>
      fin_cases i <;> norm_num [z, r, profileRadius, farAxis, farDirection, determinant]

theorem long_chord_corner_midpoint_reach :
    1+Real.sqrt ((63/50)^2)*Real.sqrt (1-(695/1000)^2) <
      (11/4)*Real.sqrt ((695/1000)^2) := by
  apply reach_of_polynomials <;> norm_num [determinant]

theorem long_chord_corner_band_reaches :
    let p := ((983/1000 : ℝ)*(55/73))^2
    let q := ((983/1000 : ℝ)*(48/73))^2
    1+Real.sqrt ((123/100)^2)*Real.sqrt (1-p) < (99/40)*Real.sqrt p ∧
    1+Real.sqrt ((123/100)^2)*Real.sqrt (1-q) < (121/40)*Real.sqrt q := by
  dsimp only
  constructor <;> (apply reach_of_polynomials <;> norm_num [determinant])

theorem long_chord_corner_radius_constants :
    (695/1000 : ℝ)^2 < (1-(2/11)^2)/2 ∧
    (983/1000 : ℝ)^2 < 1-(2/11)^2 ∧
    1+(69/100 : ℝ)^2 < (63/50)^2*(1-2/(11/2)^2) ∧
    1+(73/100 : ℝ)^2 < (63/50)^2*(1-2*(62/100)^2/(11/2)^2) ∧
    1+(74/100 : ℝ)^2 < (63/50)^2*(1-2*(54/100)^2/(11/2)^2) ∧
    1+(69/100 : ℝ)^2 < (123/100)^2*(1-2*(52/100)^2/(11/2)^2) := by
  norm_num

private theorem corner_from_section_reach (x y l b : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hb : 0 ≤ b)
    (hl : 1+(1/2+b)^2 < l) (h : l ≤ (1/2+x)^2+(1/2+y)^2) : b < x ∧ b < y := by
  have hx1 : (1/2+x)^2 ≤ 1 := by
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ 1/2+x) (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by linarith : 1/2+x ≤ 1)
    simpa using hs
  have hy1 : (1/2+y)^2 ≤ 1 := by
    have hs := (sq_le_sq₀ (by linarith : 0 ≤ 1/2+y) (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (by linarith : 1/2+y ≤ 1)
    simpa using hs
  constructor
  · by_contra! hn
    have hx2 := (sq_le_sq₀ (by linarith : 0 ≤ 1/2+x) (by linarith : 0 ≤ 1/2+b)).mpr
      (by linarith : 1/2+x ≤ 1/2+b)
    linarith only [hl,h,hx2,hy1]
  · by_contra! hn
    have hy2 := (sq_le_sq₀ (by linarith : 0 ≤ 1/2+y) (by linarith : 0 ≤ 1/2+b)).mpr
      (by linarith : 1/2+y ≤ 1/2+b)
    linarith only [hl,h,hy2,hx1]

private theorem corner_midpoint_step (x y c b d : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2) (hd : 0 ≤ d)
    (hxlo : b ≤ x) (hylo : b ≤ y)
    (hc : 1-((1-2*x)^2+(1-2*y)^2)/(11/2)^2 ≤ c)
    (h : c*(63/50)^2 ≤ (1/2+x)^2+(1/2+y)^2)
    (hnext : 1+(1/2+d)^2 < (63/50)^2*(1-2*(1-2*b)^2/(11/2)^2)) : d < x ∧ d < y := by
  have he₁ := (sq_le_sq₀ (by linarith : 0 ≤ 1-2*x) (by linarith : 0 ≤ 1-2*b)).mpr
      (by linarith : 1-2*x ≤ 1-2*b)
  have he₂ := (sq_le_sq₀ (by linarith : 0 ≤ 1-2*y) (by linarith : 0 ≤ 1-2*b)).mpr
      (by linarith : 1-2*y ≤ 1-2*b)
  apply corner_from_section_reach x y (c*(63/50)^2) d hx hx' hy hy' hd _ h
  have he : (1-2*x)^2+(1-2*y)^2 ≤ 2*(1-2*b)^2 := by linarith only [he₁,he₂]
  have hdiv := div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ (11/2)^2)
  have hc' := (sub_le_sub_left hdiv (1 : ℝ)).trans hc
  calc
    _ < (63/50)^2*(1-2*(1-2*b)^2/(11/2)^2) := hnext
    _ ≤ (63/50)^2*c := mul_le_mul_of_nonneg_left hc' (by norm_num)
    _ = _ := mul_comm _ _

theorem long_chord_midpoint_corner_bound (x y c : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 ≤ y) (hy' : y ≤ 1/2)
    (hc : 1-((1-2*x)^2+(1-2*y)^2)/(11/2)^2 ≤ c)
    (h : c*(63/50)^2 ≤ (1/2+x)^2+(1/2+y)^2) : 6/25 < x ∧ 6/25 < y := by
  have h₁ := corner_midpoint_step x y c 0 (19/100) hx hx' hy hy' (by norm_num) hx hy hc h (by norm_num)
  have h₂ := corner_midpoint_step x y c (19/100) (23/100) hx hx' hy hy' (by norm_num)
    h₁.1.le h₁.2.le hc h (by norm_num)
  exact corner_midpoint_step x y c (23/100) (6/25) hx hx' hy hy' (by norm_num)
    h₂.1.le h₂.2.le hc h (by norm_num)

end OrourkeSofa
