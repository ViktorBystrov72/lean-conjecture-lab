import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import ConnectedCore

namespace OrourkeSofa.Stress

/-- Normalized force balance tested on material dilations. -/
theorem mass_split (pos neg : ℝ) (mass : pos + neg = 1)
    (dilation : pos - 4*neg = 0) : pos = 4/5 ∧ neg = 1/5 := by
  constructor <;> linarith

/-- d is the absolute material longitudinal separation. The transverse
contribution to a negative contact is bounded below by minus sqrt two. -/
theorem negative_cut (D d s transverse : ℝ) (h : 0 < d) (hd : d ≤ D)
    (contact : s*d + transverse = -4) (ht : -(Real.sqrt 2) ≤ transverse) :
    s ≤ -(4-Real.sqrt 2)/D := by
  have hD : 0 < D := lt_of_lt_of_le h hd
  have hsqrt : Real.sqrt 2 < 4 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hn : s ≤ 0 := by
    by_contra! hs
    nlinarith [mul_pos hs h]
  apply (le_div_iff₀ hD).2
  nlinarith only [contact, ht, mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hd)]

abbrev Vec := Fin 3 → ℝ

def dot (u v : Vec) : ℝ := u 0*v 0 + u 1*v 1 + u 2*v 2

def cross (u v : Vec) : Vec :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

/-- The differential of a material chord coordinate under an angular
velocity is its torque paired with that velocity. -/
theorem torque_term (direction velocity chord : Vec) :
    dot direction (cross velocity chord) = dot velocity (cross chord direction) := by
  simp [dot,cross]
  ring

/-- A pure axial contact contributes the sum of the horizontal offsets
with a negative sign in the selected angular test. -/
theorem opposite_torque (p q : Vec) :
    dot ![-1,0,1] (cross (p-q) ![0,1,0]) =
      -((q 0-p 0)+(q 2-p 2)) := by
  simp [dot,cross]

/-- Dilation and length variation fix the normalized masses when the relaxed
value has a derivative at the chosen length. -/
theorem stationary_mass_and_slope (M V slope weight neg : ℝ)
    (hweight : 0 < weight) (dilation : 1 - (M+1)*neg = 3*weight*V)
    (length : neg = -weight*slope) :
    weight = 1/(3*V-(M+1)*slope) ∧ neg = -slope/(3*V-(M+1)*slope) := by
  let denominator := 3*V-(M+1)*slope
  have hprod : weight*denominator = 1 := by
    unfold denominator
    rw [length] at dilation
    nlinarith only [dilation]
  have hden : 0 < denominator := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hweight.le h
    linarith only [hn, hprod]
  constructor
  · exact (eq_div_iff hden.ne').2 hprod
  · apply (eq_div_iff hden.ne').2
    calc
      neg*denominator = -slope*(weight*denominator) := by
        rw [length]
        ring
      _ = -slope := by rw [hprod, mul_one]

/-- A bound on growth from the left gives a positive objective multiplier
with a quantitative lower bound. -/
theorem stationary_left_slope (M V C weight neg : ℝ)
    (hM : 0 ≤ M+1) (hV : 0 < V) (hC : 0 ≤ C)
    (dilation : 1 - (M+1)*neg = 3*weight*V)
    (length : neg ≤ C*weight) :
    1/(3*V+(M+1)*C) ≤ weight := by
  have hden : 0 < 3*V+(M+1)*C := by
    linarith [mul_nonneg hM hC]
  apply (div_le_iff₀ hden).2
  nlinarith only [mul_le_mul_of_nonneg_left length hM, dilation]

/-- The bridge inclination bounds the total permissible interval cost. -/
theorem axial_cover_budget (m : ℝ) (h : 7/9 ≤ m) :
    4/m ≤ 36/7 ∧ 36/7 < (6 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  apply (div_le_iff₀ (show 0 < m by linarith)).2
  linarith

/-- A collection of unit-wall contacts within that budget has at most five
members because each reciprocal cost is at least one. -/
theorem axial_cover_count (n : ℕ) (cost : ℝ) (hunit : (n : ℝ) ≤ cost)
    (hbudget : cost ≤ 36/7) : n ≤ 5 := by
  by_contra! h
  have hn : (6 : ℝ) ≤ n := by exact_mod_cast h
  linarith

theorem endpoint_chain_count_four (m γ : ℝ) (hm : 4/5 < m)
    (hsmall : γ*(1+5*m) < 5*m-4) :
    (4+γ)/(m*(1-γ)) < 5 := by
  have hγ' : γ < 1 := by
    by_contra! h
    have hlarge := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 1+5*m by linarith)
    linarith only [hlarge,hsmall]
  apply (div_lt_iff₀ (mul_pos (by linarith) (sub_pos.mpr hγ'))).2
  nlinarith only [hsmall]

theorem endpoint_chain_count_five (m γ : ℝ) (hm : 7/9 ≤ m) (hγ : γ ≤ 1/100) :
    (4+γ)/(m*(1-γ)) < 6 := by
  have hden : (7/9 : ℝ)*(99/100) ≤ m*(1-γ) :=
    mul_le_mul hm (by linarith) (by norm_num) (by linarith)
  apply (div_lt_iff₀ (show 0 < m*(1-γ) by linarith only [hden])).2
  linarith only [hden,hγ]

/-- Five units of axial deformation leave strict margins for the chevron's
ordinary and opposite height contacts. -/
theorem chevron_axial_margins (β C : ℝ) (hb : 0 ≤ β) (hb' : β ≤ 1/16)
    (hC : 0 ≤ C) (hunit : C^2+2*β^2 = 1) :
    -1+5*β ≤ -(11/16) ∧ 4-5*C < -(11/16) := by
  have hb2 : β^2 ≤ (1/16)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb')
      (show 0 ≤ 1/16+β by linarith)]
  have hc' : 15/16 < C := by
    by_contra! hc
    have hc2 : C^2 ≤ (15/16)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc)
        (show 0 ≤ 15/16+C by linarith)]
    linarith only [hc2, hb2, hunit]
  constructor <;> linarith

/-- A unit normal gap measured from a true outer support bounds the
corresponding longitudinal distance from that end. -/
theorem anchored_contact_station (p d transverse allowance : ℝ) (hp : 0 < p)
    (hgap : p*d+transverse ≤ 1) (hterr : -allowance ≤ transverse) :
    d ≤ (1+allowance)/p := by
  apply (le_div_iff₀ hp).2
  nlinarith only [hgap, hterr]

theorem adjacent_contact_transverse_budget (c d h j : ℝ) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hh : 0 ≤ h) (hj : 0 ≤ j) (hcs : h^2 = 2*(c^2-1)) (hds : j^2 = 2*(d^2-1)) :
    (h+j)^2 ≤ 2*(c+d)^2-8 := by
  have hprod : 1 ≤ c*d := by
    calc
      1 ≤ d := hd
      _ = 1*d := by ring
      _ ≤ c*d := mul_le_mul_of_nonneg_right hc (by linarith)
  have hnonneg : 0 ≤ 2*(c*d-1) := by linarith
  have hsquare : (h*j)^2 ≤ (2*(c*d-1))^2 := by
    rw [mul_pow, hcs, hds]
    nlinarith only [sq_nonneg (c-d)]
  have hp := (sq_le_sq₀ (mul_nonneg hh hj) hnonneg).1 hsquare
  nlinarith only [hcs, hds, hp]

theorem four_edge_support_constants :
    (160/33 : ℝ) < 5 ∧
    (33/40 : ℝ)^2+(23/40)^2 > 1 ∧
    (236/125 : ℝ) > 40/23 ∧
    (173/100+2 : ℝ)^2 < 14 ∧
    2*((173/100 : ℝ)^2-1) < 4 ∧
    2*(160/33-1-173/100 : ℝ)^2 < 9 ∧
    2*(160/33-1-40/23 : ℝ)^2 < 9 ∧
    (13/4 : ℝ)^2 < 14 := by
  norm_num

/-- At one above the minimum of a coordinate of width at least four,
there is no following global-support contact in that same direction. -/
theorem aligned_support_step_stops (lo hi a b : ℝ) (hwidth : lo+4 ≤ hi)
    (ha : a = lo+1) (hb : lo ≤ b) :
    ¬ (b-a = 1 ∧ (a = lo ∨ b = hi)) ∧ b-a ≠ -4 := by
  refine ⟨?_, by linarith⟩
  rintro ⟨h, hlo | hhi⟩ <;> linarith

theorem supported_chain_witness_constants :
    (7/8 : ℝ)^2+2*(30/16^2) = 1 ∧
    (32/7-2 : ℝ)^2*(30/16^2) < 1 ∧
    (32/7 : ℝ)*(7/8) = 4 ∧
    (32/7 : ℝ) < 160/33 ∧
    (9/7 : ℝ)^2 = 1+2*(4/7)^2 ∧
    2*(4/7 : ℝ)^2 < 1 ∧ 2*(55/126 : ℝ)^2+1/2 < 1 := by
  norm_num

private theorem convex_combination_le_max (u v t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*u+t*v ≤ max u v := by
  by_cases huv : u ≤ v
  · rw [max_eq_right huv]
    have hprod := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr ht1)
    nlinarith
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [max_eq_left hvu]
    have hprod := mul_nonneg (sub_nonneg.mpr hvu) ht0
    nlinarith

/-- In coordinates based at the square corner `(1/2,-1/2)`, the normalized
diagonal coordinates of every point of the entrance square satisfy the
diamond constraint used by the support-transition witness test. -/
theorem square_projection_bounds (y z : ℝ)
    (hy0 : -(1/2 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : -(1/2 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    let Q : ℝ := (1-y+z)/2
    let Z : ℝ := (y+z)/2
    0 ≤ Q ∧ Q ≤ 1 ∧ |Z| ≤ min Q (1-Q) := by
  dsimp
  constructor
  · nlinarith
  constructor
  · nlinarith
  · apply le_min
    · apply abs_le.mpr
      constructor <;> nlinarith
    · apply abs_le.mpr
      constructor <;> nlinarith

/-- Centering a unit square and changing to its two diagonal coordinates gives
the exact entrance-tube bound used by the rigid bridge map. -/
theorem centered_entrance_square_diagonal_bound (u v : ℝ)
    (hu0 : -(1/2 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : -(1/2 : ℝ)≤v) (hv1 : v≤1/2) :
    |(u-v)/Real.sqrt 2|+|(u+v)/Real.sqrt 2|≤1/Real.sqrt 2 := by
  have hsum : |u-v|+|u+v|≤1 := by
    by_cases hu : 0≤u
    · by_cases hv : 0≤v
      · by_cases huv : u≤v
        · calc
            |u-v|+|u+v|=(v-u)+(u+v) := by
              rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              ring
            _=2*v := by ring
            _≤1 := by linarith
        · have hvu : v≤u := le_of_not_ge huv
          calc
            |u-v|+|u+v|=(u-v)+(u+v) := by
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            _=2*u := by ring
            _≤1 := by linarith
      · have hv' : v≤0 := le_of_not_ge hv
        by_cases huw : u≤-v
        · calc
            |u-v|+|u+v|=(u-v)+(-(u+v)) := by
              rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
            _=-2*v := by ring
            _≤1 := by linarith [hv0]
        · have huw' : -v≤u := le_of_not_ge huw
          calc
            |u-v|+|u+v|=(u-v)+(u+v) := by
              rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            _=2*u := by ring
            _≤1 := by linarith
    · have hu' : u≤0 := le_of_not_ge hu
      by_cases hv : 0≤v
      · by_cases hvu : v≤-u
        · calc
            |u-v|+|u+v|=(v-u)+(-(u+v)) := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              ring
            _=-2*u := by ring
            _≤1 := by linarith [hu0]
        · have huv : -u≤v := le_of_not_ge hvu
          calc
            |u-v|+|u+v|=(v-u)+(u+v) := by
              rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
              ring
            _=2*v := by ring
            _≤1 := by linarith
      · have hv' : v≤0 := le_of_not_ge hv
        by_cases huv : u≤v
        · calc
            |u-v|+|u+v|=(v-u)+(-(u+v)) := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
              ring
            _=-2*u := by ring
            _≤1 := by linarith [hu0]
        · have hvu : v≤u := le_of_not_ge huv
          calc
            |u-v|+|u+v|=(u-v)+(-(u+v)) := by
              rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
            _=-2*v := by ring
            _≤1 := by linarith [hv0]
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hdiv : |u-v|/Real.sqrt 2+|u+v|/Real.sqrt 2≤1/Real.sqrt 2 := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hspos).2 hsum
  simpa [abs_div, abs_of_pos hspos] using hdiv

/-- Exact support-transition lemma. On each half of `[0,1]`, the upper
envelope is affine, so its maximum is at an endpoint. The middle endpoint is
strict by Cauchy--Schwarz and `2*(55/126)^2+1/2 < 1`. -/
theorem support_transition_no_unit_witness
    (Q Z X a b : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hZ : |Z| ≤ min Q (1-Q))
    (hX : X ≤ (36-17*Q)/63)
    (ha : 0 ≤ a) (hunit : a^2+b^2=1) :
    Real.sqrt 2 * (a*X+|b| * |Z|) < 1 := by
  let r : ℝ := Real.sqrt 2
  let bb : ℝ := |b|
  let g0 : ℝ := a*(4/7)
  let gm : ℝ := a*(55/126)+bb*(1/2)
  let g1 : ℝ := a*(19/63)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrnonneg : 0 ≤ r := le_of_lt hrpos
  have hrsq : r^2=2 := by dsimp [r]; exact Real.sq_sqrt (by norm_num)
  have hrlt : r < 7/4 := by
    dsimp [r]
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hbbSq : bb^2=b^2 := by dsimp [bb]; exact sq_abs b
  have hunit' : a^2+bb^2=1 := by rw [hbbSq]; exact hunit
  have haLe : a ≤ 1 := by nlinarith [sq_nonneg bb]
  have hg0 : r*g0 < 1 := by
    dsimp [g0]
    nlinarith [mul_nonneg (sub_nonneg.mpr haLe) hrnonneg, hrlt]
  have hgmSq : gm^2 ≤ (55/126 : ℝ)^2+(1/2)^2 := by
    dsimp [gm]
    nlinarith [sq_nonneg ((55/126 : ℝ)*bb-(1/2)*a), hunit']
  have hgmNonneg : 0 ≤ gm := by dsimp [gm]; positivity
  have hgmSqScaled : (r*gm)^2 < 1 := by
    rw [mul_pow, hrsq]
    norm_num at *
    nlinarith [hgmSq]
  have hgm : r*gm < 1 := by
    have hscaledNonneg : 0 ≤ r*gm := mul_nonneg hrnonneg hgmNonneg
    nlinarith [hgmSqScaled]
  have hg1 : r*g1 < 1 := by
    dsimp [g1]
    nlinarith [mul_nonneg (sub_nonneg.mpr haLe) hrnonneg, hrlt]
  have hF : a*X+bb*|Z| ≤ a*((36-17*Q)/63)+bb*min Q (1-Q) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hX ha)
      (mul_le_mul_of_nonneg_left hZ (abs_nonneg b))
  by_cases hleft : Q ≤ 1/2
  · have hmin : min Q (1-Q)=Q := min_eq_left (by linarith)
    have hF' : a*X+bb*|Z| ≤ a*((36-17*Q)/63)+bb*Q := by
      simpa [hmin] using hF
    have hline : a*((36-17*Q)/63)+bb*Q
        = (1-2*Q)*g0+(2*Q)*gm := by
      dsimp [g0,gm,bb]
      ring
    have ht0 : 0 ≤ 2*Q := by linarith
    have ht1 : 2*Q ≤ 1 := by linarith
    have hconv := convex_combination_le_max (r*g0) (r*gm) (2*Q) ht0 ht1
    change r*(a*X+|b| * |Z|)<1
    calc
      r*(a*X+|b| * |Z|) ≤ r*(a*((36-17*Q)/63)+bb*Q) := by
        exact mul_le_mul_of_nonneg_left hF' hrnonneg
      _ = (1-2*Q)*(r*g0)+(2*Q)*(r*gm) := by rw [hline]; ring
      _ ≤ max (r*g0) (r*gm) := hconv
      _ < 1 := max_lt hg0 hgm
  · have hright : 1/2 ≤ Q := by linarith
    have hmin : min Q (1-Q)=1-Q := min_eq_right (by linarith)
    have hF' : a*X+bb*|Z| ≤ a*((36-17*Q)/63)+bb*(1-Q) := by
      simpa [hmin] using hF
    have hline : a*((36-17*Q)/63)+bb*(1-Q)
        = (1-(2*Q-1))*gm+(2*Q-1)*g1 := by
      dsimp [g0,gm,g1,bb]
      ring
    have ht0 : 0 ≤ 2*Q-1 := by linarith
    have ht1 : 2*Q-1 ≤ 1 := by linarith
    have hconv := convex_combination_le_max (r*gm) (r*g1) (2*Q-1) ht0 ht1
    change r*(a*X+|b| * |Z|)<1
    calc
      r*(a*X+|b| * |Z|) ≤ r*(a*((36-17*Q)/63)+bb*(1-Q)) := by
        exact mul_le_mul_of_nonneg_left hF' hrnonneg
      _ = (1-(2*Q-1))*(r*gm)+(2*Q-1)*(r*g1) := by rw [hline]; ring
      _ ≤ max (r*gm) (r*g1) := hconv
      _ < 1 := max_lt hgm hg1

/-- The upper-support inequality of edge 3 implies the normalized longitudinal
coordinate bound needed by the generic witness lemma. Here `delta` is the
longitudinal displacement from the shared edge point, and `Q` is the
normalized square coordinate. -/
theorem edge3_support_gives_transverse_bound
    (Q delta : ℝ) (hEdge3 : delta-(8/7)*Q ≤ 9/7) :
    (4/9)*delta-(7/9)*Q ≤ (36-17*Q)/63 := by
  nlinarith [hEdge3]

/-- The normalized edge-3 support inequality is exactly the raw support
functional with slope `(4/7,-4/7)` based at the shared point
`(1/2,-1/2)`. -/
theorem edge3_raw_support_normalizes
    (y z delta : ℝ)
    (hEdge3Raw : delta+(4/7)*(y-z-1) ≤ 9/7) :
    delta-(8/7)*((1-y+z)/2) ≤ 9/7 := by
  nlinarith [hEdge3Raw]

/-- The global upper support `s+(4/7)y-(4/7)z ≤ 29/7` of edge 3,
whose shared point is `(16/7,1/2,-1/2)`, gives the raw relative
support inequality used above. In a body-level application this premise must
hold for every point of the same body; this theorem handles one arbitrary
material point. -/
theorem edge3_global_support_to_raw_bound
    (station y z : ℝ)
    (hSupport : station+(4/7)*y-(4/7)*z ≤ 29/7) :
    (station-16/7)+(4/7)*(y-z-1) ≤ 9/7 := by
  nlinarith [hSupport]

/-- The two normalized coordinates used by the witness lemma are precisely
the coordinates in the orthonormal transverse frame
`xi=(4*sqrt(2)/9)e+(7/9)h` and `eta`, where
`h=(0,1,-1)/sqrt(2)` and `eta=(0,1,1)/sqrt(2)`. -/
theorem support_transition_frame_coordinates (y z delta : ℝ) :
    Real.sqrt 2*((4/9)*delta-(7/9)*((1-y+z)/2))
      = (4*Real.sqrt 2/9)*delta+(7/9)*((y-z-1)/Real.sqrt 2) ∧
    Real.sqrt 2*((y+z)/2)=(y+z)/Real.sqrt 2 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  constructor
  · field_simp [hspos]
    rw [hs]
    ring
  · field_simp [hspos]
    rw [hs]
    ring

/-- Pointwise composition for an arbitrary material point in the entrance
square. `hEdge3Support` is the global edge-3 support inequality of the same
body, instantiated at this point; the square bounds hold for every material
point because the body lies in the entrance tube. Applying the theorem to all
material points excludes the unit transverse witness required to realize edge
2 as an individual elbow contact in this particular five-point pattern. It
does not exclude other contact chains. -/
theorem support_transition_extra_point_excluded
    (y z station a b : ℝ)
    (hy0 : -(1/2 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : -(1/2 : ℝ) ≤ z) (hz1 : z ≤ 1/2)
    (hEdge3Support : station+(4/7)*y-(4/7)*z ≤ 29/7)
    (ha : 0 ≤ a) (hunit : a^2+b^2=1) :
    Real.sqrt 2 * (a*((4/9)*(station-16/7)-(7/9)*((1-y+z)/2))
      + |b| * |(y+z)/2|) < 1 := by
  let Q : ℝ := (1-y+z)/2
  let Z : ℝ := (y+z)/2
  have hsquare := square_projection_bounds y z hy0 hy1 hz0 hz1
  have hQ0 : 0 ≤ Q := hsquare.1
  have hQ1 : Q ≤ 1 := hsquare.2.1
  have hZ : |Z| ≤ min Q (1-Q) := hsquare.2.2
  have hEdge3Raw := edge3_global_support_to_raw_bound station y z hEdge3Support
  have hEdge3 := edge3_raw_support_normalizes y z (station-16/7) hEdge3Raw
  have hX := edge3_support_gives_transverse_bound Q (station-16/7)
    (by simpa [Q] using hEdge3)
  simpa [Q,Z] using support_transition_no_unit_witness
    Q Z ((4/9)*(station-16/7)-(7/9)*Q) a b hQ0 hQ1 hZ hX ha hunit

private theorem merged_chain_convex_combination_le_max (u v t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)*u+t*v ≤ max u v := by
  by_cases huv : u ≤ v
  · rw [max_eq_right huv]
    have hprod := mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr ht1)
    nlinarith
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [max_eq_left hvu]
    have hprod := mul_nonneg (sub_nonneg.mpr hvu) ht0
    nlinarith

set_option maxHeartbeats 600000
/-- A second exact diamond-envelope estimate for the three-edge chain obtained
by merging its two middle edges. -/
theorem merged_chain_no_unit_transverse_witness
    (Q Z X A b : ℝ)
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hZ : |Z| ≤ min Q (1-Q))
    (hX : X ≤ Real.sqrt 275/(18*Real.sqrt 2)-(7/18)*Q)
    (hA : 0 ≤ A) (hunit : A^2+b^2=1) :
    Real.sqrt 2*(A*X+|b| * |Z|)<1 := by
  let r : ℝ := Real.sqrt 2
  let c : ℝ := Real.sqrt 275/(18*r)
  let bb : ℝ := |b|
  let g0 : ℝ := A*c
  let gm : ℝ := A*(c-7/36)+bb*(1/2)
  let g1 : ℝ := A*(c-7/18)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrnonneg : 0 ≤ r := le_of_lt hrpos
  have hrsq : r^2=2 := by dsimp [r]; exact Real.sq_sqrt (by norm_num)
  have hrlt : r < 2 := by
    dsimp [r]
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hs275 : (Real.sqrt 275)^2=275 := Real.sq_sqrt (by norm_num)
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcSq : c^2=275/648 := by
    dsimp [c]
    rw [div_pow, mul_pow, hs275, hrsq]
    norm_num
  have hcGt : 5/9 < c := by
    by_contra h
    have hcLe : c ≤ 5/9 := le_of_not_gt h
    have hsLe : c^2 ≤ (5/9 : ℝ)^2 :=
      (sq_le_sq₀ hcpos.le (by norm_num)).2 hcLe
    nlinarith [hcSq, hsLe]
  have hcLt : c < 2/3 := by
    by_contra h
    have hcGe : 2/3 ≤ c := le_of_not_gt h
    have hsGe : (2/3 : ℝ)^2 ≤ c^2 :=
      (sq_le_sq₀ (by norm_num) hcpos.le).2 hcGe
    nlinarith [hcSq, hsGe]
  have hbbSq : bb^2=b^2 := by dsimp [bb]; exact sq_abs b
  have hunit' : A^2+bb^2=1 := by rw [hbbSq]; exact hunit
  have hALe : A ≤ 1 := by nlinarith [sq_nonneg bb]
  have hrcSq : (r*c)^2<1 := by
    rw [mul_pow, hrsq]
    nlinarith [hcSq]
  have hg0 : r*g0<1 := by
    dsimp [g0]
    have hmul := mul_nonneg (sub_nonneg.mpr hALe) (mul_nonneg hrnonneg hcpos.le)
    nlinarith [hrcSq, hmul]
  have hmidNorm : 2*((c-7/36)^2+(1/2 : ℝ)^2)<1 := by
    nlinarith [hcSq, hcGt]
  have hgmSq : gm^2 ≤ (c-7/36)^2+(1/2 : ℝ)^2 := by
    dsimp [gm]
    nlinarith [sq_nonneg ((c-7/36)*bb-(1/2)*A), hunit']
  have hgmNonneg : 0 ≤ gm := by
    have hcmid : 0 ≤ c-7/36 := by linarith [hcGt]
    dsimp [gm]
    positivity
  have hgmSqScaled : (r*gm)^2<1 := by
    rw [mul_pow, hrsq]
    nlinarith [hgmSq, hmidNorm]
  have hgm : r*gm<1 := by
    have hscaledNonneg : 0 ≤ r*gm := mul_nonneg hrnonneg hgmNonneg
    nlinarith [hgmSqScaled]
  have hcoefNonneg : 0 ≤ c-7/18 := by linarith
  have hcoefLe : c-7/18 < 5/18 := by linarith
  have hAd : A*(c-7/18) ≤ c-7/18 := by
    calc
      A*(c-7/18) ≤ 1*(c-7/18) := mul_le_mul_of_nonneg_right hALe hcoefNonneg
      _ = c-7/18 := by ring
  have hrcoef : r*(c-7/18)<5/9 := by
    have hmul := mul_le_mul_of_nonneg_left hcoefLe.le hrnonneg
    have hmul' : r*(5/18)<2*(5/18) := mul_lt_mul_of_pos_right hrlt (by norm_num)
    calc
      r*(c-7/18) ≤ r*(5/18) := hmul
      _ < 2*(5/18) := hmul'
      _ = 5/9 := by norm_num
  have hg1 : r*g1<1 := by
    dsimp [g1]
    have hmul := mul_le_mul_of_nonneg_left hAd hrnonneg
    calc
      r*(A*(c-7/18)) ≤ r*(c-7/18) := hmul
      _ < 5/9 := hrcoef
      _ < 1 := by norm_num
  have hF : A*X+bb*|Z| ≤ A*(c-(7/18)*Q)+bb*min Q (1-Q) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hX hA)
      (mul_le_mul_of_nonneg_left hZ (abs_nonneg b))
  by_cases hleft : Q≤1/2
  · have hmin : min Q (1-Q)=Q := min_eq_left (by linarith)
    have hF' : A*X+bb*|Z|≤A*(c-(7/18)*Q)+bb*Q := by
      simpa [hmin] using hF
    have hline : A*(c-(7/18)*Q)+bb*Q=(1-2*Q)*g0+(2*Q)*gm := by
      dsimp [g0,gm,bb]
      ring
    have ht0 : 0≤2*Q := by linarith
    have ht1 : 2*Q≤1 := by linarith
    have hconv := merged_chain_convex_combination_le_max (r*g0) (r*gm) (2*Q) ht0 ht1
    change r*(A*X+|b| * |Z|)<1
    calc
      r*(A*X+|b| * |Z|) ≤ r*(A*(c-(7/18)*Q)+bb*Q) :=
        mul_le_mul_of_nonneg_left hF' hrnonneg
      _ = (1-2*Q)*(r*g0)+(2*Q)*(r*gm) := by rw [hline]; ring
      _ ≤ max (r*g0) (r*gm) := hconv
      _ < 1 := max_lt hg0 hgm
  · have hright : 1/2≤Q := by linarith
    have hmin : min Q (1-Q)=1-Q := min_eq_right (by linarith)
    have hF' : A*X+bb*|Z|≤A*(c-(7/18)*Q)+bb*(1-Q) := by
      simpa [hmin] using hF
    have hline : A*(c-(7/18)*Q)+bb*(1-Q)
        =(1-(2*Q-1))*gm+(2*Q-1)*g1 := by
      dsimp [g0,gm,g1,bb]
      ring
    have ht0 : 0≤2*Q-1 := by linarith
    have ht1 : 2*Q-1≤1 := by linarith
    have hconv := merged_chain_convex_combination_le_max (r*gm) (r*g1) (2*Q-1) ht0 ht1
    change r*(A*X+|b| * |Z|)<1
    calc
      r*(A*X+|b| * |Z|) ≤ r*(A*(c-(7/18)*Q)+bb*(1-Q)) :=
        mul_le_mul_of_nonneg_left hF' hrnonneg
      _ = (1-(2*Q-1))*(r*gm)+(2*Q-1)*(r*g1) := by rw [hline]; ring
      _ ≤ max (r*gm) (r*g1) := hconv
      _ < 1 := max_lt hgm hg1

/-- The marked first point forces the `xi` coefficient of a transverse
direction for the reversed lower-support test of the merged middle edge to be
nonpositive. -/
theorem merged_edge_first_point_signs :
    0 < 7/18+(Real.sqrt 275/18)*Real.sqrt 2 ∧
    (7*Real.sqrt 2-Real.sqrt 275)/18<0 := by
  have h275 : (Real.sqrt 275)^2=275 := Real.sq_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hroot : 7*Real.sqrt 2<Real.sqrt 275 := by
    apply (Real.lt_sqrt (by norm_num)).2
    nlinarith [h2]
  constructor
  · positivity
  · linarith [hroot]

theorem merged_edge_direction_xi_nonpositive (a : ℝ)
    (hpoint : 0≤a*((7*Real.sqrt 2-Real.sqrt 275)/18)) : a≤0 := by
  have hcoef : (7*Real.sqrt 2-Real.sqrt 275)/18<0 :=
    merged_edge_first_point_signs.2
  by_contra! ha
  have hprod : a*((7*Real.sqrt 2-Real.sqrt 275)/18)<0 := mul_neg_of_pos_of_neg ha hcoef
  linarith

/-- Pointwise no-witness bound for the three-edge merged-chain pattern. The
edge-1 global minimum of the same body supplies `station≥0`; the entrance tube
supplies the square bounds; and the first marked point fixes the sign of the
test direction in the reversed edge-2 test. The conclusion is only that this
merged middle edge cannot be an individual elbow contact under these
conditions; it does not eliminate other short-chain patterns. -/
theorem merged_upper_edge_extra_point_excluded
    (y z station a b : ℝ)
    (hy0 : -(1/2 : ℝ)≤y) (hy1 : y≤1/2)
    (hz0 : -(1/2 : ℝ)≤z) (hz1 : z≤1/2)
    (hstation : 0≤station)
    (hunit : a^2+b^2=1)
    (hpoint : 0≤a*((7*Real.sqrt 2-Real.sqrt 275)/18)) :
    a*((Real.sqrt 275/18)*(station-1)+(7/18)*Real.sqrt 2*((1-y+z)/2))
      + b*(Real.sqrt 2*((y+z)/2)) < 1 := by
  let Q : ℝ := (1-y+z)/2
  let Z : ℝ := (y+z)/2
  let r : ℝ := Real.sqrt 2
  let c : ℝ := Real.sqrt 275/(18*r)
  let A : ℝ := -a
  have hsquare := square_projection_bounds y z hy0 hy1 hz0 hz1
  have hQ0 : 0≤Q := hsquare.1
  have hQ1 : Q≤1 := hsquare.2.1
  have hZ : |Z|≤min Q (1-Q) := hsquare.2.2
  have haNonpos : a≤0 := merged_edge_direction_xi_nonpositive a hpoint
  have hA : 0≤A := by dsimp [A]; linarith
  have hAunit : A^2+b^2=1 := by dsimp [A]; nlinarith [hunit]
  have hrpos : 0<r := by dsimp [r]; positivity
  have hrnonneg : 0≤r := le_of_lt hrpos
  have hcpos : 0≤c := by dsimp [c]; positivity
  let xi : ℝ := (Real.sqrt 275/18)*(station-1)+(7/18)*r*Q
  have hX : -xi/r≤c-(7/18)*Q := by
    have hidentity : -xi/r=c*(1-station)-(7/18)*Q := by
      dsimp [xi,c]
      field_simp [ne_of_gt hrpos]
      ring
    rw [hidentity]
    have hstation' : 1-station≤1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstation' hcpos
    linarith
  have hprojected : A*(-xi/r)+b*Z≤A*(c-(7/18)*Q)+|b| * |Z| := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hX hA)
      (calc
        b*Z≤|b*Z| := le_abs_self _
      _=|b| * |Z| := abs_mul _ _)
  have hbound := merged_chain_no_unit_transverse_witness
    Q Z (c-(7/18)*Q) A b hQ0 hQ1 hZ (by rfl) hA hAunit
  have hidentity : a*xi+b*(r*Z)=r*(A*(-xi/r)+b*Z) := by
    dsimp [A]
    field_simp [ne_of_gt hrpos]
  change a*xi+b*(r*Z)<1
  calc
    a*xi+b*(r*Z)=r*(A*(-xi/r)+b*Z) := hidentity
    _≤r*(A*(c-(7/18)*Q)+|b| * |Z|) := mul_le_mul_of_nonneg_left hprojected hrnonneg
    _<1 := hbound

/-- Exact length and cost data for the three-edge candidate obtained by
merging the two middle edges of the five-point support configuration. -/
theorem merged_three_edge_candidate_constants :
    (7/18 : ℝ)^2+(Real.sqrt 275/18)^2=1 ∧
    (7/18 : ℝ)*(18/7)=1 ∧
    (25/7-1 : ℝ)*(7/18)=1 ∧
    (1+18/7+1 : ℝ)=32/7 ∧
    4/(7/8 : ℝ)=32/7 ∧
    (32/7 : ℝ)*(7/8)=4 := by
  have h275 : (Real.sqrt 275)^2=275 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (Real.sqrt 275/18)^2=(Real.sqrt 275)^2/(18^2) by exact div_pow _ _ _]
    rw [h275]
    norm_num
  all_goals norm_num

/-- At the merged middle contact, the affine support values on the five
marked points are `-K, 1+K, 16/7+K, 25/7+K, 32/7-K`; the fourth point is a
global maximizer because `K>1`. -/
theorem merged_three_edge_middle_support_values :
    let K : ℝ := Real.sqrt 275/(7*Real.sqrt 2)
    (-K ≤ 25/7 + K) ∧ (1+K ≤ 25/7 + K) ∧
    (16/7 + K ≤ 25/7 + K) ∧ (32/7 - K ≤ 25/7 + K) := by
  dsimp
  have h275 : 7*Real.sqrt 2<Real.sqrt 275 := by
    apply (Real.lt_sqrt (by norm_num)).2
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have hK : 1<Real.sqrt 275/(7*Real.sqrt 2) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [h275]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- An exact pair of unit contact normals for the two-edge chain from the
lower endpoint to the upper endpoint through the middle station `16/7`. -/
theorem two_edge_chain_normals_exist :
    ∃ k l : ℝ, k^2+l^2=1 ∧
      k*(16/7)+l*Real.sqrt 2=1 ∧ 1/2<k ∧ l<0 := by
  let q : ℝ := Real.sqrt 610
  let k : ℝ := 7*(16+q)/354
  let l : ℝ := (49-8*q)/(177*Real.sqrt 2)
  have hq2 : q^2=610 := by dsimp [q]; exact Real.sq_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hqgt : 10<q := by
    dsimp [q]
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hunit : k^2+l^2=1 := by
    dsimp [k,l]
    field_simp [ne_of_gt hspos]
    nlinarith [hq2,hs2]
  have hgap : k*(16/7)+l*Real.sqrt 2=1 := by
    dsimp [k,l]
    field_simp [ne_of_gt hspos]
    ring
  have hkhalf : 1/2<k := by
    dsimp [k]
    nlinarith [hqgt]
  have hlneg : l<0 := by
    dsimp [l]
    have hden : 0<177*Real.sqrt 2 := by positivity
    apply (div_lt_iff₀ hden).2
    nlinarith [hqgt]
  exact ⟨k,l,hunit,hgap,hkhalf,hlneg⟩

/-- With the same two normal coefficients, the first edge is supported below
by station zero and the second edge is supported above by station `32/7` on
the three marked diagonal points. Both normalized contact gaps are exactly one. -/
theorem two_edge_chain_support_order (k l : ℝ)
    (hk : 0<k) (hgap : k*(16/7)+l*Real.sqrt 2=1) :
    (-(l/Real.sqrt 2)<k*(16/7)+l/Real.sqrt 2) ∧
    (-(l/Real.sqrt 2)<k*(32/7)-l/Real.sqrt 2) ∧
    (k*(16/7)-l/Real.sqrt 2<k*(32/7)+l/Real.sqrt 2) ∧
    (l/Real.sqrt 2<k*(32/7)+l/Real.sqrt 2) := by
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hgap' : k*(16/7)+l/Real.sqrt 2+l/Real.sqrt 2=1 := by
    have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have htwol : l/Real.sqrt 2+l/Real.sqrt 2=l*Real.sqrt 2 := by
      field_simp [ne_of_gt hspos]
      nlinarith [hs2]
    calc
      k*(16/7)+l/Real.sqrt 2+l/Real.sqrt 2
          = k*(16/7)+(l/Real.sqrt 2+l/Real.sqrt 2) := by ring
      _ = k*(16/7)+l*Real.sqrt 2 := by rw [htwol]
      _ = 1 := hgap
  have hscale : 0<k*(32/7-16/7) := mul_pos hk (by norm_num)
  have hwhole : 0<k*(32/7) := mul_pos hk (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [hgap']
  · linarith [hwhole]
  · linarith [hgap']
  · linarith [hwhole]

/-- The two-edge support candidate has total reciprocal-normal cost below the
`32/7` bridge budget, so contact cost alone does not rule it out. -/
theorem two_edge_chain_cost_fits_bridge_budget (k : ℝ) (hk : 1/2<k) :
    2/k<4 ∧ 4<4/(7/8 : ℝ) ∧ 4/(7/8 : ℝ)=32/7 := by
  have hkpos : 0<k := by linarith
  constructor
  · apply (div_lt_iff₀ hkpos).2
    linarith
  constructor
  · apply (lt_div_iff₀ (by norm_num : (0:ℝ)<7/8)).2
    norm_num
  · field_simp
    norm_num

/-- Quantitative separation at the lower hinge of the merged-chain bridge
pose. In coordinates `(x,y,z)` of that pose, every point with `x,z≥0` and
`y≤1` has entrance-tube diagonal gauge strictly greater than one. This
includes the entire lower/middle overlap, so it misses the unit entrance
square tube. -/
theorem symmetric_bridge_hinge_gauge_lower_bound
    (x y z d k D : ℝ)
    (hx0 : 0≤x) (hy1 : y≤1) (hz0 : 0≤z)
    (hd0 : 0≤d) (hk0 : 0≤k) (hk1 : k≤1)
    (hA : 0≤d*(D-2)) :
    k*(2*d*(D-1)-1) ≤
      |x-z+d*(D-2)|+k*(x+z+d*D-1)+2*d*(1-y) := by
  let A : ℝ := d*(D-2)
  let B : ℝ := d*D-1
  let u : ℝ := x-z
  have hTriangle : A≤|x-z+A|+|u| := by
    calc
      A=|A| := (abs_of_nonneg (by simpa [A] using hA)).symm
      _=|(x-z+A)+(-u)| := by
        congr 1
        dsimp [u]
        ring
      _≤|x-z+A|+|-u| := abs_add_le _ _
      _=|x-z+A|+|u| := by rw [abs_neg]
  have hweighted : k*A≤|x-z+A|+k*|u| := by
    have hleft := mul_le_mul_of_nonneg_left hTriangle hk0
    have hright : k*(|x-z+A|+|u|)≤|x-z+A|+k*|u| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (abs_nonneg (x-z+A))]
    nlinarith [hleft, hright]
  have hUZ : |u|≤x+z := by
    dsimp [u]
    apply abs_le.mpr
    constructor <;> linarith
  have hscaled : k*(A+B)≤|x-z+A|+k*(x+z+B) := by
    calc
      k*(A+B)=k*A+k*B := by ring
      _≤(|x-z+A|+k*|u|)+k*B := by nlinarith [hweighted]
      _≤|x-z+A|+k*(x+z)+k*B := by
        have hmul := mul_le_mul_of_nonneg_left hUZ hk0
        nlinarith [hmul]
      _=|x-z+A|+k*(x+z+B) := by ring
  have hscaled' : k*(A+B)≤|x-z+d*(D-2)|+k*(x+z+d*D-1) := by
    calc
      k*(A+B)≤|x-z+A|+k*(x+z+B) := hscaled
      _=|x-z+d*(D-2)|+k*(x+z+d*D-1) := by dsimp [A,B]; ring
  calc
    k*(2*d*(D-1)-1)=k*(A+B) := by dsimp [A,B]; ring
    _≤|x-z+d*(D-2)|+k*(x+z+d*D-1) := hscaled'
    _≤|x-z+d*(D-2)|+k*(x+z+d*D-1)+2*d*(1-y) := by
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hd0)
        (by linarith))

/-- Under the K4 bridge height condition `kD=4`, symmetric inclination
`k²+2d²=1`, and `7/9≤k≤9/10`, the lower-hinge gauge exceeds one. -/
theorem symmetric_bridge_hinge_threshold
    (d k D : ℝ) (hd0 : 0≤d) (hklo : 7/9≤k) (hkhi : k≤9/10)
    (hunit : k^2+2*d^2=1) (hheight : k*D=4) :
    1<k*(2*d*(D-1)-1) := by
  have hkpos : 0<k := by linarith
  have hkSq : k^2≤(9/10 : ℝ)^2 :=
    (sq_le_sq₀ (by linarith) (by norm_num)).2 hkhi
  have hdSq : 19/200≤d^2 := by nlinarith [hunit,hkSq]
  have hrat : (361/3844 : ℝ)<19/200 := by norm_num
  have hthresholdSq : (19/62 : ℝ)^2<d^2 := by nlinarith [hdSq,hrat]
  have hdgt : 19/62<d := (sq_lt_sq₀ (by norm_num) hd0).1 hthresholdSq
  have hcoeff : 31/5≤8-2*k := by linarith [hkhi]
  have hcoeffMul := mul_le_mul_of_nonneg_left hcoeff hd0
  have hdBound : 19/10<d*(31/5) := by nlinarith [hdgt]
  have htarget : 1+k<d*(8-2*k) := by linarith [hcoeffMul,hdBound,hkhi]
  have hidentity : k*(2*d*(D-1)-1)=d*(8-2*k)-k := by
    calc
      k*(2*d*(D-1)-1)=2*d*(k*D)-2*k*d-k := by ring
      _=d*(8-2*k)-k := by rw [hheight]; ring
  rw [hidentity]
  linarith [htarget]

def symmetricBridgeHingePolynomial (k : ℝ) : ℝ :=
  31-49*k+18*k^2-2*k^3

/-- For symmetric height-four bridge endpoints, the scalar lower-hinge
obstruction is controlled exactly by one cubic polynomial. Its zero is the
critical inclination for this particular tube/endpoint configuration. -/
theorem symmetric_bridge_hinge_threshold_iff_polynomial
    (d k D : ℝ) (hd0 : 0≤d) (hklo : 7/9≤k) (hkhi : k<1)
    (hunit : k^2+2*d^2=1) (hheight : k*D=4) :
    (1<k*(2*d*(D-1)-1)) ↔ 0<symmetricBridgeHingePolynomial k := by
  have hkpos : 0<k := by linarith
  have hkSqLt : k^2<1 := by nlinarith [hklo,hkhi]
  have hdSqPos : 0<d^2 := by nlinarith [hunit,hkSqLt]
  have hdpos : 0<d := by
    by_contra h
    have hdle : d≤0 := le_of_not_gt h
    have hdEq : d=0 := le_antisymm hdle hd0
    rw [hdEq] at hdSqPos
    norm_num at hdSqPos
  have hidentity : k*(2*d*(D-1)-1)=d*(8-2*k)-k := by
    calc
      k*(2*d*(D-1)-1)=2*d*(k*D)-2*k*d-k := by ring
      _=d*(8-2*k)-k := by rw [hheight]; ring
  have hcoeffPos : 0<1+k := by linarith
  have haxisPos : 0<d*(8-2*k) := mul_pos hdpos (by linarith [hkhi])
  have hdSq : d^2=(1-k^2)/2 := by nlinarith [hunit]
  have hpolyId :
      (d*(8-2*k))^2-(1+k)^2=
        (1+k)*symmetricBridgeHingePolynomial k := by
    dsimp [symmetricBridgeHingePolynomial]
    rw [mul_pow, hdSq]
    ring
  constructor
  · intro h
    rw [hidentity] at h
    have hlin : 1+k<d*(8-2*k) := by linarith
    have hsquare : (1+k)^2<(d*(8-2*k))^2 :=
      (sq_lt_sq₀ hcoeffPos.le haxisPos.le).2 hlin
    have hdiff : 0<(d*(8-2*k))^2-(1+k)^2 := by nlinarith [hsquare]
    rw [hpolyId] at hdiff
    by_contra hp
    have hpolyNonpos : symmetricBridgeHingePolynomial k≤0 := le_of_not_gt hp
    have hprod : (1+k)*symmetricBridgeHingePolynomial k≤0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeffPos.le hpolyNonpos
    linarith
  · intro hp
    have hprod : 0<(1+k)*symmetricBridgeHingePolynomial k :=
      mul_pos hcoeffPos hp
    have hsquare : (1+k)^2<(d*(8-2*k))^2 := by
      have hdiff : 0<(d*(8-2*k))^2-(1+k)^2 := by rw [hpolyId]; exact hprod
      linarith
    have hlin : 1+k<d*(8-2*k) :=
      (sq_lt_sq₀ hcoeffPos.le haxisPos.le).1 hsquare
    rw [hidentity]
    linarith

/-- Exact rational sign bracket for the symmetric hinge threshold polynomial. -/
theorem symmetric_bridge_hinge_polynomial_sign_bracket :
    0<symmetricBridgeHingePolynomial (90102/100000) ∧
    symmetricBridgeHingePolynomial (90103/100000)<0 := by
  norm_num [symmetricBridgeHingePolynomial]

theorem symmetric_bridge_hinge_polynomial_strictly_decreasing
    (a b : ℝ) (ha0 : 7/9≤a) (hb1 : b≤1) (hab : a<b) :
    symmetricBridgeHingePolynomial b < symmetricBridgeHingePolynomial a := by
  have hsum : a+b≤2 := by linarith
  have hquad : 0≤a^2+a*b+b^2 := by
    nlinarith [sq_nonneg a,sq_nonneg b,mul_nonneg (by linarith : 0≤a) (by linarith : 0≤b)]
  have hfactor : symmetricBridgeHingePolynomial a-symmetricBridgeHingePolynomial b =
      (b-a)*(49-18*(a+b)+2*(a^2+a*b+b^2)) := by
    dsimp [symmetricBridgeHingePolynomial]
    ring
  have hcoef : 0<49-18*(a+b)+2*(a^2+a*b+b^2) := by
    nlinarith [hsum,hquad]
  have hprod : 0<(b-a)*(49-18*(a+b)+2*(a^2+a*b+b^2)) :=
    mul_pos (sub_pos.mpr hab) hcoef
  rw [← hfactor] at hprod
  linarith

/-- The exact symmetric-family hinge cutoff is the unique zero of the cubic
in `(0.90102,0.90103)`. -/
theorem symmetric_bridge_hinge_critical_root_unique :
    ∃! k : ℝ,
      k∈Set.Icc (90102/100000) (90103/100000) ∧ symmetricBridgeHingePolynomial k=0 := by
  have hcontinuous : Continuous (fun k : ℝ => symmetricBridgeHingePolynomial k) := by
    unfold symmetricBridgeHingePolynomial
    fun_prop
  have hab : (90102/100000 : ℝ)≤90103/100000 := by norm_num
  have himage := intermediate_value_Icc' hab hcontinuous.continuousOn
  have hsign := symmetric_bridge_hinge_polynomial_sign_bracket
  have hzero : (0:ℝ)∈Set.Icc
      (symmetricBridgeHingePolynomial (90103/100000))
      (symmetricBridgeHingePolynomial (90102/100000)) :=
    ⟨le_of_lt hsign.2,le_of_lt hsign.1⟩
  obtain ⟨k,hkIcc,hkval⟩ := himage hzero
  have hkval' : symmetricBridgeHingePolynomial k=0 := by simpa using hkval
  refine ⟨k,⟨hkIcc,hkval'⟩,?_⟩
  intro k' hk'
  rcases hk' with ⟨hk'Icc,hk'val⟩
  by_cases hkk' : k<k'
  · have hmon := symmetric_bridge_hinge_polynomial_strictly_decreasing
      k k' (by linarith [hkIcc.1]) (by linarith [hk'Icc.2]) hkk'
    rw [hkval',hk'val] at hmon
    norm_num at hmon
  · have hle : k'≤k := le_of_not_gt hkk'
    by_cases heq : k'=k
    · exact heq
    · have hlt : k'<k := lt_of_le_of_ne hle heq
      have hmon := symmetric_bridge_hinge_polynomial_strictly_decreasing
        k' k (by linarith [hk'Icc.1]) (by linarith [hkIcc.2]) hlt
      rw [hk'val,hkval'] at hmon
      norm_num at hmon

/-- For every lower-hinge point in the symmetric bridge family over this
inclination interval, the entrance-square diagonal gauge is strictly greater
than one. -/
theorem symmetric_bridge_no_lower_hinge_point
    (x y z d k D : ℝ)
    (hx0 : 0≤x) (hy1 : y≤1) (hz0 : 0≤z)
    (hd0 : 0≤d) (hklo : 7/9≤k) (hkhi : k≤9/10)
    (hunit : k^2+2*d^2=1) (hheight : k*D=4)
    (hA : 0≤d*(D-2)) (hB : 0≤d*D-1) :
    1 < |x-z+d*(D-2)|+
      |-k*(x+z+d*D-1)+2*d*(y-1)| := by
  have hthreshold := symmetric_bridge_hinge_threshold d k D hd0 hklo hkhi hunit hheight
  have hbound := symmetric_bridge_hinge_gauge_lower_bound
    x y z d k D hx0 hy1 hz0 hd0 (by linarith [hklo]) (by linarith [hkhi]) hA
  have hsum : 0≤x+z+d*D-1 := by linarith [hx0,hz0,hB]
  have hHorizontal : 0≤k*(x+z+d*D-1) :=
    mul_nonneg (by linarith [hklo]) hsum
  have hVertical : 0≤2*d*(1-y) := mul_nonneg (mul_nonneg (by norm_num) hd0) (by linarith)
  have hinner : -k*(x+z+d*D-1)+2*d*(y-1)≤0 := by
    nlinarith [hHorizontal,hVertical]
  rw [abs_of_nonpos hinner]
  have hterm :
      -(-k*(x+z+d*D-1)+2*d*(y-1))
        = k*(x+z+d*D-1)+2*d*(1-y) := by ring
  rw [hterm]
  have hbound' :
      k*(2*d*(D-1)-1)≤|x-z+d*(D-2)|+
        (k*(x+z+d*D-1)+2*d*(1-y)) := by
    calc
      k*(2*d*(D-1)-1)≤|x-z+d*(D-2)|+k*(x+z+d*D-1)+2*d*(1-y) := hbound
      _=|x-z+d*(D-2)|+(k*(x+z+d*D-1)+2*d*(1-y)) := by ring
  exact lt_of_lt_of_le hthreshold hbound'

/-- In the symmetric bridge family, every unit-axis height-four pose with
`7/9≤k≤9/10` has no entrance-tube point in the lower hinge. The required
nonnegative semiaxes follow from the unit-axis and height-gap identities. -/
theorem symmetric_bridge_low_pitch_band_no_hinge_point
    (x y z d k D : ℝ)
    (hx0 : 0≤x) (hy1 : y≤1) (hz0 : 0≤z)
    (hd0 : 0≤d) (hklo : 7/9≤k) (hkhi : k≤9/10)
    (hunit : k^2+2*d^2=1) (hheight : k*D=4) :
    1 < |x-z+d*(D-2)|+
      |-k*(x+z+d*D-1)+2*d*(y-1)| := by
  have hkpos : 0<k := by linarith
  have hkSq : k^2≤(9/10 : ℝ)^2 :=
    (sq_le_sq₀ (by linarith) (by norm_num)).2 hkhi
  have hdSq : 19/200≤d^2 := by nlinarith [hunit,hkSq]
  have hrat : (361/3844 : ℝ)<19/200 := by norm_num
  have hthresholdSq : (19/62 : ℝ)^2<d^2 := by nlinarith [hdSq,hrat]
  have hdgt : 19/62<d := (sq_lt_sq₀ (by norm_num) hd0).1 hthresholdSq
  have hDge : 2≤D := by
    by_contra h
    have hDlt : D<2 := lt_of_not_ge h
    have hmul := mul_lt_mul_of_pos_left hDlt hkpos
    rw [hheight] at hmul
    nlinarith [hkhi]
  have hA : 0≤d*(D-2) := mul_nonneg hd0 (by linarith)
  have h4d : k<4*d := by nlinarith [hdgt,hkhi]
  have hrel : k*(d*D)=4*d := by
    calc
      k*(d*D)=d*(k*D) := by ring
      _=4*d := by rw [hheight]; ring
  have hB : 0≤d*D-1 := by
    by_contra h
    have hB' : d*D-1≤0 := (lt_of_not_ge h).le
    have hmul := mul_le_mul_of_nonneg_left hB' hkpos.le
    nlinarith [hrel,h4d,hmul]
  exact symmetric_bridge_no_lower_hinge_point
    x y z d k D hx0 hy1 hz0 hd0 hklo hkhi hunit hheight hA hB

/-- The symmetric hinge obstruction does not extend to all bridge pitches.
At `k=24/25`, the specific lower-hinge point below lies inside the entrance
square tube, despite having the same height-gap-four endpoint normalization. -/
theorem symmetric_bridge_high_pitch_hinge_witness :
    let s : ℝ := Real.sqrt 2
    let d : ℝ := 7/(25*s)
    let k : ℝ := 24/25
    let D : ℝ := 25/6
    let z : ℝ := d*(D-2)
    k^2+2*d^2=1 ∧ k*D=4 ∧ 0≤z ∧ z≤1 ∧
      |0-z+d*(D-2)|+
        |-k*(z+d*D-1)+2*d*(1-1)|<1 := by
  let s : ℝ := Real.sqrt 2
  let d : ℝ := 7/(25*s)
  let k : ℝ := 24/25
  let D : ℝ := 25/6
  let z : ℝ := d*(D-2)
  have hspos : 0<s := by dsimp [s]; positivity
  have hs2 : s^2=2 := by dsimp [s]; exact Real.sq_sqrt (by norm_num)
  have hslo : 7/5<s := by
    dsimp [s]
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hshi : s<3/2 := by
    dsimp [s]
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hunit : k^2+2*d^2=1 := by
    dsimp [k,d]
    field_simp [ne_of_gt hspos]
    rw [hs2]
    norm_num
  have hheight : k*D=4 := by dsimp [k,D]; norm_num
  have hzEq : z=91/(150*s) := by
    dsimp [z,d,D]
    field_simp [ne_of_gt hspos]
    ring
  have hsumEq : z+d*D-1=133/(75*s)-1 := by
    rw [hzEq]
    dsimp [d,D]
    field_simp [ne_of_gt hspos]
    ring
  have hratioLo : (266/225 : ℝ)<133/(75*s) := by
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith [hshi]
  have hsumPos : 0<z+d*D-1 := by rw [hsumEq]; linarith [hratioLo]
  have hratioHi : 133/(75*s)<19/15 := by
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [hslo]
  have hsumLt : z+d*D-1<4/15 := by rw [hsumEq]; linarith [hratioHi]
  have hdpos : 0<d := by dsimp [d]; positivity
  have hDminus : 0<D-2 := by dsimp [D]; norm_num
  have hz0 : 0≤z := by dsimp [z]; exact (mul_pos hdpos hDminus).le
  have hzlt : z<1 := by
    rw [hzEq]
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [hslo]
  have hfirst : 0-z+d*(D-2)=0 := by dsimp [z]; ring
  have hkpos : 0<k := by norm_num [k]
  have hprod : 0<k*(z+d*D-1) := mul_pos hkpos hsumPos
  have hneg : -k*(z+d*D-1)≤0 := by nlinarith [hprod]
  have habs : |-k*(z+d*D-1)+2*d*(1-1)|=k*(z+d*D-1) := by
    rw [show (1:ℝ)-1=0 by norm_num]
    simp only [mul_zero, add_zero]
    rw [abs_of_nonpos hneg]
    ring
  have hcost : k*(z+d*D-1)<1 := by
    calc
      k*(z+d*D-1)<k*(4/15) := mul_lt_mul_of_pos_left hsumLt hkpos
      _<1 := by norm_num [k]
  have hfinal :
      |0-z+d*(D-2)|+|-k*(z+d*D-1)+2*d*(1-1)|<1 := by
    rw [hfirst,abs_zero,habs]
    simpa using hcost
  exact ⟨hunit,hheight,hz0,hzlt.le,hfinal⟩

/-- Above the exact cubic cutoff, the minimizing lower-hinge point
`(x,y,z)=(0,1,d(D-2))` is inside the entry tube throughout the rest of the
symmetric height-four bridge family. -/
theorem symmetric_bridge_cubic_nonpositive_has_hinge_witness
    (d k D : ℝ) (hd0 : 0≤d) (hklo : 9/10≤k) (hkhi : k<1)
    (hunit : k^2+2*d^2=1) (hheight : k*D=4)
    (hpoly : symmetricBridgeHingePolynomial k≤0) :
    ∃ z, 0≤z ∧ z≤1 ∧
      |0-z+d*(D-2)|+|-k*(z+d*D-1)+2*d*(1-1)|≤1 := by
  have hkpos :0<k := by linarith
  have hkSqLo : (9/10 : ℝ)^2≤k^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).2 hklo
  have hdSqHi : d^2≤19/200 := by nlinarith [hunit,hkSqLo]
  have hDgt4 : 4<D := by
    by_contra h
    have hDle : D≤4 := le_of_not_gt h
    have hmul := mul_le_mul_of_nonneg_left hDle hkpos.le
    rw [hheight] at hmul
    nlinarith [hkhi]
  have hmulD : (9/10 : ℝ)*D≤4 := by
    have hmul : (9/10 : ℝ)*D≤k*D :=
      mul_le_mul_of_nonneg_right hklo (by linarith [hDgt4])
    rw [hheight] at hmul
    exact hmul
  have hDhi : D≤40/9 := by nlinarith [hmulD]
  have hspanlo : 0≤D-2 := by linarith [hDgt4]
  have hspanhi : D-2≤22/9 := by linarith [hDhi]
  have hspanSq : (D-2)^2≤(22/9 : ℝ)^2 :=
    (sq_le_sq₀ hspanlo (by norm_num)).2 hspanhi
  let z : ℝ := d*(D-2)
  have hz0 : 0≤z := by dsimp [z]; exact mul_nonneg hd0 hspanlo
  have hzSq : z^2≤(19/200 : ℝ)*(22/9)^2 := by
    dsimp [z]
    rw [mul_pow]
    have hleft := mul_le_mul_of_nonneg_left hspanSq (sq_nonneg d)
    have hright := mul_le_mul_of_nonneg_right hdSqHi (sq_nonneg (22/9 : ℝ))
    nlinarith [hleft,hright]
  have hcap : (19/200 : ℝ)*(22/9)^2<1 := by norm_num
  have hzSqLt : z^2<1 := lt_of_le_of_lt hzSq hcap
  have hzSqLe : z^2≤(1:ℝ)^2 := by nlinarith [hzSqLt]
  have hz1 : z≤1 := (sq_le_sq₀ hz0 (by norm_num)).1 hzSqLe
  let S : ℝ := z+d*D-1
  have hSeq : S=2*d*(D-1)-1 := by dsimp [S,z]; ring
  have hcriterion := symmetric_bridge_hinge_threshold_iff_polynomial
    d k D hd0 (by linarith [hklo]) hkhi hunit hheight
  have hnot : ¬1<k*S := by
    intro h
    have hthreshold : 1<k*(2*d*(D-1)-1) := by
      rw [← hSeq]
      exact h
    have hpositive := hcriterion.mp hthreshold
    linarith [hpoly]
  have hfirst : 0-z+d*(D-2)=0 := by dsimp [z]; ring
  have hsecond : -k*(z+d*D-1)+2*d*(1-1)=-(k*S) := by
    dsimp [S]
    norm_num
  have hGauge :
      |0-z+d*(D-2)|+|-k*(z+d*D-1)+2*d*(1-1)|=|k*S| := by
    rw [hfirst,hsecond]
    simp
  refine ⟨z,hz0,hz1,?_⟩
  by_cases hSnonneg : 0≤S
  · have hKS : k*S≤1 := le_of_not_gt hnot
    rw [hGauge,abs_of_nonneg (mul_nonneg hkpos.le hSnonneg)]
    exact hKS
  · have hSneg : S<0 := lt_of_not_ge hSnonneg
    rw [hGauge]
    have hdpos : 0<d := by
      by_contra h
      have hdle : d≤0 := le_of_not_gt h
      have hdEq : d=0 := le_antisymm hdle hd0
      rw [hdEq] at hunit
      nlinarith [hkhi]
    have hDminus : 0<D-1 := by linarith [hDgt4]
    have htwod : 0<2*d*(D-1) := mul_pos (mul_pos (by norm_num) hdpos) hDminus
    have hminus : -S<1 := by rw [hSeq]; linarith [htwod]
    have hproduct : k*(-S)<1 := by
      have hmul := mul_lt_mul_of_pos_left hminus hkpos
      linarith [hkhi]
    have hKSnonpos : k*S≤0 := mul_nonpos_of_nonneg_of_nonpos hkpos.le hSneg.le
    calc
      |k*S| = -(k*S) := abs_of_nonpos hKSnonpos
      _ = k*(-S) := by ring
      _ ≤ 1 := le_of_lt hproduct

/-- A translated version of the symmetric bridge frame, based at the lower
marked point rather than at a square corner. `H,G` are the square's scaled
diagonal coordinates, so the entrance tube is `|H|+|G|≤1`. -/
noncomputable def symmetricOffsetBridgeWorld
    (d k _D a station H G : ℝ) : OrourkeSofa.K4Point :=
  ( -a+d*station+(H+a/2)/2-k*G/2,
    (1+k*station+d*G,
     d*station-(H+a/2)/2-k*G/2))

/-- The lower point, the two lower/upper hinge points, and the upper point of
an offset bridge polyline have the exact displayed world coordinates. -/
theorem symmetric_offset_bridge_polyline_vertices :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeWorld d k D a 0 (-a/2) 0=(-a,(1,0)) ∧
    symmetricOffsetBridgeWorld d k D a (d*a) (a/2) (-k*a)=(0,(1,0)) ∧
    symmetricOffsetBridgeWorld d k D a (D-d*a) (a/2) (k*a)=(1,(5,1)) ∧
    symmetricOffsetBridgeWorld d k D a D (-a/2) 0=(1,(5,d*D)) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hunit : k^2+2*d^2=1 := by
    dsimp [k,d]
    have hs30 : (Real.sqrt 30)^2=30 := Real.sq_sqrt (by norm_num)
    nlinarith [hs30]
  have hheight : k*D=4 := by dsimp [k,D]; norm_num
  have hfirst : d*D=a+1 := by dsimp [a]; ring
  have hhalf : d^2+k^2/2=1/2 := by linear_combination hunit / 2
  have hlowZ : d^2+(k^2-1)/2=0 := by linear_combination hunit / 2
  have hhighZ : d^2+(1+k^2)/2=1 := by linear_combination hunit / 2
  have hhalfA := congrArg (fun q : ℝ => a*q) hhalf
  have hlowZA := congrArg (fun q : ℝ => a*q) hlowZ
  have hhighZA := congrArg (fun q : ℝ => a*q) hhighZ
  dsimp only [symmetricOffsetBridgeWorld]
  refine ⟨?_,?_,?_,?_⟩
  · apply Prod.ext
    · dsimp [symmetricOffsetBridgeWorld]
      ring
    · apply Prod.ext <;> dsimp [symmetricOffsetBridgeWorld] <;> ring
  · apply Prod.ext
    · dsimp [symmetricOffsetBridgeWorld]
      linear_combination hhalfA
    · apply Prod.ext
      · dsimp [symmetricOffsetBridgeWorld]
        nlinarith [hheight,hfirst]
      · dsimp [symmetricOffsetBridgeWorld]
        linear_combination hhalfA
  · apply Prod.ext
    · dsimp [symmetricOffsetBridgeWorld]
      linear_combination hfirst - hhalfA
    · apply Prod.ext
      · dsimp [symmetricOffsetBridgeWorld]
        calc
          1+k*(D-d*a)+d*(k*a)=1+k*D := by ring
          _=5 := by rw [hheight]; norm_num
      · dsimp [symmetricOffsetBridgeWorld]
        linear_combination hfirst - hhalfA
  · apply Prod.ext
    · dsimp [symmetricOffsetBridgeWorld]
      rw [hfirst]
      ring
    · apply Prod.ext
      · dsimp [symmetricOffsetBridgeWorld]
        rw [hheight]
        ring
      · dsimp [symmetricOffsetBridgeWorld]
        ring

/-- The four material vertices of the offset bridge polyline fit in the
entrance square. The two hinge vertices use the worst diagonal norm `11a/8`. -/
theorem symmetric_offset_bridge_vertices_fit_entry_square :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    |a/2|+|0|≤1 ∧
    |a/2|+|-k*a|≤1 ∧
    |a/2|+|k*a|≤1 := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hs30lo : (5:ℝ)<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hs30hi : Real.sqrt 30<6 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have ha0 : 0<a := by dsimp [a,d,D]; nlinarith [hs30lo]
  have haHi : a<5/7 := by dsimp [a,d,D]; nlinarith [hs30hi]
  have hdiag : a/2+k*a<1 := by dsimp [k]; nlinarith [haHi]
  have haHalf : 0 ≤ a/2 := by linarith [ha0]
  have hka : 0 ≤ k*a := mul_nonneg (by norm_num [k]) ha0.le
  constructor
  · rw [abs_of_nonneg haHalf, abs_zero]
    nlinarith [haHi]
  constructor
  · rw [abs_of_nonneg haHalf, abs_of_nonpos (by linarith [hka])]
    simpa [k] using (le_of_lt hdiag)
  · rw [abs_of_nonneg haHalf, abs_of_nonneg hka]
    simpa [k] using (le_of_lt hdiag)

/-- Coordinatewise affine interpolation in the corridor's world coordinates. -/
def k4WorldLerp (p q : OrourkeSofa.K4Point) (t : ℝ) : OrourkeSofa.K4Point :=
  ((1-t)*p.1+t*q.1,
    ((1-t)*p.2.1+t*q.2.1, (1-t)*p.2.2+t*q.2.2))

/-- The offset rigid frame is affine in its three material coordinates, hence
it maps every material segment to the straight world segment joining its
endpoint images. -/
theorem symmetric_offset_bridge_world_lerp
    (d k D a s₀ H₀ G₀ s₁ H₁ G₁ t : ℝ) :
    symmetricOffsetBridgeWorld d k D a
        ((1-t)*s₀+t*s₁) ((1-t)*H₀+t*H₁) ((1-t)*G₀+t*G₁)
      = k4WorldLerp
          (symmetricOffsetBridgeWorld d k D a s₀ H₀ G₀)
          (symmetricOffsetBridgeWorld d k D a s₁ H₁ G₁) t := by
  apply Prod.ext
  · dsimp [symmetricOffsetBridgeWorld, k4WorldLerp]
    ring
  · apply Prod.ext <;> dsimp [symmetricOffsetBridgeWorld, k4WorldLerp] <;> ring

/-- Convexity of the entrance square's diagonal cross-section. -/
theorem affine_segment_stays_in_transverse_diamond
    (t H₀ G₀ H₁ G₁ : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : |H₀|+|G₀|≤1) (h₁ : |H₁|+|G₁|≤1) :
    |(1-t)*H₀+t*H₁|+|(1-t)*G₀+t*G₁|≤1 := by
  have ht0 : 0≤t := ht.1
  have h1mt0 : 0≤1-t := by linarith [ht.2]
  calc
    |(1-t)*H₀+t*H₁|+|(1-t)*G₀+t*G₁|
      ≤ (|(1-t)*H₀|+|t*H₁|)+(|(1-t)*G₀|+|t*G₁|) := by
        exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = (1-t)*|H₀|+t*|H₁|+(1-t)*|G₀|+t*|G₁| := by
        rw [abs_mul, abs_of_nonneg h1mt0, abs_mul, abs_of_nonneg ht0,
          abs_mul, abs_of_nonneg h1mt0, abs_mul, abs_of_nonneg ht0]
        ring
    _ = (1-t)*(|H₀|+|G₀|)+t*(|H₁|+|G₁|) := by ring
    _ ≤ (1-t)*1+t*1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left h₀ h1mt0)
          (mul_le_mul_of_nonneg_left h₁ ht0)
    _ = 1 := by ring

/-- Three material-coordinate parametrizations of the offset bridge. -/
noncomputable def symmetricOffsetBridgeLowerEdge (d k D a t : ℝ) : OrourkeSofa.K4Point :=
  symmetricOffsetBridgeWorld d k D a (t*d*a) (a*(t-1/2)) (-k*a*t)

noncomputable def symmetricOffsetBridgeMiddleEdge (d k D a t : ℝ) : OrourkeSofa.K4Point :=
  symmetricOffsetBridgeWorld d k D a (d*a+t*(D-2*d*a)) (a/2) (k*a*(2*t-1))

noncomputable def symmetricOffsetBridgeUpperEdge (d k D a t : ℝ) : OrourkeSofa.K4Point :=
  symmetricOffsetBridgeWorld d k D a (D-d*a+t*d*a) (a*(1/2-t)) (k*a*(1-t))

/-- The full lower edge is the straight world segment from the entrance wing
to its hinge. -/
theorem symmetric_offset_bridge_lower_edge_formula (t : ℝ) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeLowerEdge d k D a t = (a*(t-1),(1,0)) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hvertices := symmetric_offset_bridge_polyline_vertices
  dsimp only at hvertices
  change symmetricOffsetBridgeWorld d k D a (t*d*a) (a*(t-1/2)) (-k*a*t) = _
  rw [show t*d*a=(1-t)*0+t*(d*a) by ring,
      show a*(t-1/2)=(1-t)*(-a/2)+t*(a/2) by ring,
      show -k*a*t=(1-t)*0+t*(-k*a) by ring,
      symmetric_offset_bridge_world_lerp]
  rw [hvertices.1, hvertices.2.1]
  simp [k4WorldLerp]
  ring

/-- The full middle edge runs diagonally through the core, from `(0,1,0)` to
`(1,5,1)`. -/
theorem symmetric_offset_bridge_middle_edge_formula (t : ℝ) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeMiddleEdge d k D a t = (t,(1+4*t,t)) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hvertices := symmetric_offset_bridge_polyline_vertices
  dsimp only at hvertices
  change symmetricOffsetBridgeWorld d k D a
    (d*a+t*(D-2*d*a)) (a/2) (k*a*(2*t-1)) = _
  rw [show d*a+t*(D-2*d*a)=((1-t)*(d*a)+t*(D-d*a)) by ring,
      show a/2=(1-t)*(a/2)+t*(a/2) by ring,
      show k*a*(2*t-1)=(1-t)*(-k*a)+t*(k*a) by ring,
      symmetric_offset_bridge_world_lerp]
  rw [hvertices.2.1, hvertices.2.2.1]
  simp [k4WorldLerp]
  ring

/-- The upper edge runs from `(1,5,1)` along the outgoing exterior arm. -/
theorem symmetric_offset_bridge_upper_edge_formula (t : ℝ) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeUpperEdge d k D a t = (1,(5,1+a*t)) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hvertices := symmetric_offset_bridge_polyline_vertices
  dsimp only at hvertices
  change symmetricOffsetBridgeWorld d k D a
    (D-d*a+t*d*a) (a*(1/2-t)) (k*a*(1-t)) = _
  rw [show D-d*a+t*d*a=((1-t)*(D-d*a)+t*D) by ring,
      show a*(1/2-t)=(1-t)*(a/2)+t*(-a/2) by ring,
      show k*a*(1-t)=(1-t)*(k*a)+t*0 by ring,
      symmetric_offset_bridge_world_lerp]
  rw [hvertices.2.2.1, hvertices.2.2.2]
  simp [k4WorldLerp]
  have hfirst : d*D=a+1 := by dsimp [a]; ring
  rw [hfirst]
  constructor <;> ring

/-- Every cross-section along all three material segments remains in the same
entrance square; this is the convexity step between the vertex checks. -/
theorem symmetric_offset_bridge_all_edges_fit_entry_square (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    |a*(t-1/2)|+|-k*a*t|≤1 ∧
    |a/2|+|k*a*(2*t-1)|≤1 ∧
    |a*(1/2-t)|+|k*a*(1-t)|≤1 := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  have hsquare := symmetric_offset_bridge_vertices_fit_entry_square
  have hstartAbs : |a/2|+|0|≤1 := by simpa [d,k,D,a] using hsquare.1
  have hstart : |-a/2|+|0|≤1 := by
    rw [show -a/2 = -(a/2) by ring, abs_neg]
    simpa using hstartAbs
  have hlowerHinge : |a/2|+|-k*a|≤1 := by simpa [d,k,D,a] using hsquare.2.1
  have hupperHinge : |a/2|+|k*a|≤1 := by simpa [d,k,D,a] using hsquare.2.2
  have hend : |-a/2|+|0|≤1 := hstart
  refine ⟨?_,?_,?_⟩
  · have hH : a*(t-1/2)=(1-t)*(-a/2)+t*(a/2) := by ring
    have hG : -k*a*t=(1-t)*0+t*(-k*a) := by ring
    rw [hH,hG]
    exact affine_segment_stays_in_transverse_diamond
      t (-a/2) 0 (a/2) (-k*a) ht hstart hlowerHinge
  · have hH : a/2=(1-t)*(a/2)+t*(a/2) := by ring
    have hG : k*a*(2*t-1)=(1-t)*(-k*a)+t*(k*a) := by ring
    rw [hH,hG]
    exact affine_segment_stays_in_transverse_diamond
      t (a/2) (-k*a) (a/2) (k*a) ht hlowerHinge hupperHinge
  · have hH : a*(1/2-t)=(1-t)*(a/2)+t*(-a/2) := by ring
    have hG : k*a*(1-t)=(1-t)*(k*a)+t*0 := by ring
    rw [hH,hG]
    exact affine_segment_stays_in_transverse_diamond
      t (a/2) (k*a) (-a/2) 0 ht hupperHinge hend

/-- Every point of the lower offset segment lies in the lower K4 arm. -/
theorem symmetric_offset_bridge_lower_edge_inside_k4 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeLowerEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  change symmetricOffsetBridgeLowerEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion
  have hFormula : symmetricOffsetBridgeLowerEdge d k D a t=(a*(t-1),(1,0)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_lower_edge_formula t
  rw [hFormula]
  have hs30lo : (5:ℝ)<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have ha0 : 0≤a := by dsimp [a,d,D]; nlinarith [hs30lo]
  have hLower : (a*(t-1),(1,0)) ∈ OrourkeSofa.k4LowerClosure := by
    simp only [OrourkeSofa.k4LowerClosure, Set.mem_prod, Set.mem_Iic, Set.mem_Icc]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos ha0 (sub_nonpos.mpr ht.2), ?_⟩
    norm_num
  exact Or.inl (Or.inl hLower)

/-- Every point of the middle offset segment lies in the central K4 core. -/
theorem symmetric_offset_bridge_middle_edge_inside_k4 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeMiddleEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  change symmetricOffsetBridgeMiddleEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion
  have hFormula : symmetricOffsetBridgeMiddleEdge d k D a t=(t,(1+4*t,t)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_middle_edge_formula t
  rw [hFormula]
  have hCore : (t,(1+4*t,t)) ∈ OrourkeSofa.k4CoreRegion := by
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨ht.1,ht.2⟩,
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ⟨ht.1,ht.2⟩⟩⟩
  exact Or.inl (Or.inr hCore)

/-- Every point of the upper offset segment lies in the outgoing K4 arm. -/
theorem symmetric_offset_bridge_upper_edge_inside_k4 (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    symmetricOffsetBridgeUpperEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  change symmetricOffsetBridgeUpperEdge d k D a t ∈ OrourkeSofa.k4CorridorRegion
  have hFormula : symmetricOffsetBridgeUpperEdge d k D a t=(1,(5,1+a*t)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_upper_edge_formula t
  rw [hFormula]
  have hs30lo : (5:ℝ)<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have ha0 : 0≤a := by dsimp [a,d,D]; nlinarith [hs30lo]
  have hUpper : (1,(5,1+a*t)) ∈ OrourkeSofa.k4UpperClosure := by
    simp only [OrourkeSofa.k4UpperClosure, Set.mem_prod, Set.mem_Icc, Set.mem_Ici]
    exact ⟨⟨by norm_num,by norm_num⟩,
      ⟨⟨by norm_num,by norm_num⟩,
        by nlinarith [mul_nonneg ha0 ht.1]⟩⟩
  exact Or.inr hUpper

noncomputable def symmetricOffsetBridgeLowerSegment (d k D a : ℝ) : Set OrourkeSofa.K4Point :=
  symmetricOffsetBridgeLowerEdge d k D a '' Set.Icc (0 : ℝ) 1

noncomputable def symmetricOffsetBridgeMiddleSegment (d k D a : ℝ) : Set OrourkeSofa.K4Point :=
  symmetricOffsetBridgeMiddleEdge d k D a '' Set.Icc (0 : ℝ) 1

noncomputable def symmetricOffsetBridgeUpperSegment (d k D a : ℝ) : Set OrourkeSofa.K4Point :=
  symmetricOffsetBridgeUpperEdge d k D a '' Set.Icc (0 : ℝ) 1

/-- The three full material segments form a compact connected centerline in a
single K4 pose. Every point stays in the same entrance square cross-section.
This is a static one-dimensional set, not a moving passage or a positive-volume
body. -/
theorem symmetric_offset_bridge_static_centerline :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let D : ℝ := 32/7
    let a : ℝ := d*D-1
    ∃ body : Set OrourkeSofa.K4Point,
      IsCompact body ∧ IsConnected body ∧
      body ⊆ OrourkeSofa.k4CorridorRegion ∧
      (∃ p, p∈body ∧ p∈OrourkeSofa.k4LowerStrictWing) ∧
      (∃ p, p∈body ∧ p∈OrourkeSofa.k4UpperStrictWing) ∧
      (∀ p, p∈body → ∃ station H G,
        p=symmetricOffsetBridgeWorld d k D a station H G ∧ |H|+|G|≤1) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  let a : ℝ := d*D-1
  let lower := symmetricOffsetBridgeLowerSegment d k D a
  let middle := symmetricOffsetBridgeMiddleSegment d k D a
  let upper := symmetricOffsetBridgeUpperSegment d k D a
  let body := (lower ∪ middle) ∪ upper
  have hs30lo : (5:ℝ)<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have ha0 : 0<a := by dsimp [a,d,D]; nlinarith [hs30lo]
  have hIccCompact : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hIccConnected : IsConnected (Set.Icc (0 : ℝ) 1) :=
    isConnected_Icc (by norm_num)
  have hLowerContinuous : Continuous (symmetricOffsetBridgeLowerEdge d k D a) := by
    change Continuous (fun t : ℝ => symmetricOffsetBridgeWorld d k D a
      (t*d*a) (a*(t-1/2)) (-k*a*t))
    dsimp [symmetricOffsetBridgeWorld]
    fun_prop
  have hMiddleContinuous : Continuous (symmetricOffsetBridgeMiddleEdge d k D a) := by
    change Continuous (fun t : ℝ => symmetricOffsetBridgeWorld d k D a
      (d*a+t*(D-2*d*a)) (a/2) (k*a*(2*t-1)))
    dsimp [symmetricOffsetBridgeWorld]
    fun_prop
  have hUpperContinuous : Continuous (symmetricOffsetBridgeUpperEdge d k D a) := by
    change Continuous (fun t : ℝ => symmetricOffsetBridgeWorld d k D a
      (D-d*a+t*d*a) (a*(1/2-t)) (k*a*(1-t)))
    dsimp [symmetricOffsetBridgeWorld]
    fun_prop
  have hLowerCompact : IsCompact lower := by
    exact hIccCompact.image hLowerContinuous
  have hMiddleCompact : IsCompact middle := by
    exact hIccCompact.image hMiddleContinuous
  have hUpperCompact : IsCompact upper := by
    exact hIccCompact.image hUpperContinuous
  have hLowerConnected : IsConnected lower := by
    exact hIccConnected.image _ hLowerContinuous.continuousOn
  have hMiddleConnected : IsConnected middle := by
    exact hIccConnected.image _ hMiddleContinuous.continuousOn
  have hUpperConnected : IsConnected upper := by
    exact hIccConnected.image _ hUpperContinuous.continuousOn
  have hLowerAtOne : symmetricOffsetBridgeLowerEdge d k D a 1=(0,(1,0)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_lower_edge_formula 1
  have hMiddleAtZero : symmetricOffsetBridgeMiddleEdge d k D a 0=(0,(1,0)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_middle_edge_formula 0
  have hMiddleAtOne : symmetricOffsetBridgeMiddleEdge d k D a 1=(1,(5,1)) := by
    have hformula : symmetricOffsetBridgeMiddleEdge d k D a 1=(1,(1+4*(1:ℝ),1)) := by
      simpa [d,k,D,a] using symmetric_offset_bridge_middle_edge_formula (1:ℝ)
    rw [hformula]
    norm_num
  have hUpperAtZero : symmetricOffsetBridgeUpperEdge d k D a 0=(1,(5,1)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_upper_edge_formula 0
  have hLowerMeet : (lower∩middle).Nonempty := by
    refine ⟨(0,(1,0)),?_,?_⟩
    · exact ⟨1,by norm_num,hLowerAtOne⟩
    · exact ⟨0,by norm_num,hMiddleAtZero⟩
  have hMiddleMeet : ((lower∪middle)∩upper).Nonempty := by
    refine ⟨(1,(5,1)),?_,?_⟩
    · exact Or.inr ⟨1,by norm_num,hMiddleAtOne⟩
    · exact ⟨0,by norm_num,hUpperAtZero⟩
  have hFirstUnionConnected : IsConnected (lower∪middle) :=
    IsConnected.union hLowerMeet hLowerConnected hMiddleConnected
  have hBodyConnected : IsConnected body := by
    dsimp [body]
    exact IsConnected.union hMiddleMeet hFirstUnionConnected hUpperConnected
  have hFirstUnionCompact : IsCompact (lower∪middle) := hLowerCompact.union hMiddleCompact
  have hBodyCompact : IsCompact body := by
    dsimp [body]
    exact hFirstUnionCompact.union hUpperCompact
  have hLowerCorridor : lower⊆OrourkeSofa.k4CorridorRegion := by
    rintro p ⟨t,ht,rfl⟩
    simpa [d,k,D,a] using symmetric_offset_bridge_lower_edge_inside_k4 t ht
  have hMiddleCorridor : middle⊆OrourkeSofa.k4CorridorRegion := by
    rintro p ⟨t,ht,rfl⟩
    simpa [d,k,D,a] using symmetric_offset_bridge_middle_edge_inside_k4 t ht
  have hUpperCorridor : upper⊆OrourkeSofa.k4CorridorRegion := by
    rintro p ⟨t,ht,rfl⟩
    simpa [d,k,D,a] using symmetric_offset_bridge_upper_edge_inside_k4 t ht
  have hBodyCorridor : body⊆OrourkeSofa.k4CorridorRegion := by
    dsimp [body]
    intro p hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · exact hLowerCorridor hp
      · exact hMiddleCorridor hp
    · exact hUpperCorridor hp
  have hLowerSquare : ∀ t∈Set.Icc (0:ℝ) 1,
      |a*(t-1/2)|+|-k*a*t|≤1 := by
    intro t ht
    have h := symmetric_offset_bridge_all_edges_fit_entry_square t ht
    simpa [d,k,D,a] using h.1
  have hMiddleSquare : ∀ t∈Set.Icc (0:ℝ) 1,
      |a/2|+|k*a*(2*t-1)|≤1 := by
    intro t ht
    have h := symmetric_offset_bridge_all_edges_fit_entry_square t ht
    simpa [d,k,D,a] using h.2.1
  have hUpperSquare : ∀ t∈Set.Icc (0:ℝ) 1,
      |a*(1/2-t)|+|k*a*(1-t)|≤1 := by
    intro t ht
    have h := symmetric_offset_bridge_all_edges_fit_entry_square t ht
    simpa [d,k,D,a] using h.2.2
  have hBodySquare : ∀ p, p∈body → ∃ station H G,
      p=symmetricOffsetBridgeWorld d k D a station H G ∧ |H|+|G|≤1 := by
    intro p hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · rcases hp with ⟨t,ht,rfl⟩
        exact ⟨t*d*a,a*(t-1/2),-k*a*t,rfl,hLowerSquare t ht⟩
      · rcases hp with ⟨t,ht,rfl⟩
        exact ⟨d*a+t*(D-2*d*a),a/2,k*a*(2*t-1),rfl,hMiddleSquare t ht⟩
    · rcases hp with ⟨t,ht,rfl⟩
      exact ⟨D-d*a+t*d*a,a*(1/2-t),k*a*(1-t),rfl,hUpperSquare t ht⟩
  have hLowerZero : symmetricOffsetBridgeLowerEdge d k D a 0=(-a,(1,0)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_lower_edge_formula 0
  have hUpperOne : symmetricOffsetBridgeUpperEdge d k D a 1=(1,(5,1+a)) := by
    simpa [d,k,D,a] using symmetric_offset_bridge_upper_edge_formula 1
  have hLowerWing : (-a,(1,0))∈OrourkeSofa.k4LowerStrictWing := by
    simp only [OrourkeSofa.k4LowerStrictWing, Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    exact ⟨neg_lt_zero.mpr ha0, by norm_num⟩
  have hUpperWing : (1,(5,1+a))∈OrourkeSofa.k4UpperStrictWing := by
    simp only [OrourkeSofa.k4UpperStrictWing, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
    exact ⟨⟨by norm_num,by norm_num⟩,
      ⟨⟨by norm_num,by norm_num⟩, by linarith [ha0]⟩⟩
  refine ⟨body,hBodyCompact,hBodyConnected,hBodyCorridor,?_,?_,hBodySquare⟩
  · refine ⟨(-a,(1,0)),?_,hLowerWing⟩
    dsimp [body,lower]
    exact Or.inl (Or.inl ⟨0,by norm_num,hLowerZero⟩)
  · refine ⟨(1,(5,1+a)),?_,hUpperWing⟩
    dsimp [body,upper]
    exact Or.inr ⟨1,by norm_num,hUpperOne⟩

theorem merged_bridge_lower_hinge_misses_entry_tube
    (x y z : ℝ)
    (hx0 : 0≤x) (hy1 : y≤1) (hz0 : 0≤z) :
    1 < |x-z+9*Real.sqrt 30/56|
      +(7/8)*(x+z+2*Real.sqrt 30/7-1)
      +(Real.sqrt 30/8)*(1-y) := by
  let A : ℝ := 9*Real.sqrt 30/56
  let B : ℝ := 2*Real.sqrt 30/7-1
  let k : ℝ := 7/8
  have hsqrt : 24/5<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; linarith [hsqrt]
  have hk0 : 0≤k := by dsimp [k]; norm_num
  have hk1 : k≤1 := by dsimp [k]; norm_num
  have hbase : 1<k*(A+B) := by
    dsimp [A,B,k]
    nlinarith [hsqrt]
  let u : ℝ := x-z
  have hTriangle : A≤|x-z+A|+|u| := by
    calc
      A=|A| := (abs_of_nonneg hA).symm
      _=|(x-z+A)+(-u)| := by
        congr 1
        dsimp [u]
        ring
      _≤ |x-z+A| + |-u| := abs_add_le _ _
      _= |x-z+A| + |u| := by rw [abs_neg]
  have hweighted : k*A≤|x-z+A|+k*|u| := by
    have hleft := mul_le_mul_of_nonneg_left hTriangle hk0
    have hright : k*(|x-z+A|+|u|)≤|x-z+A|+k*|u| := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (abs_nonneg (x-z+A))]
    nlinarith [hleft, hright]
  have hUZ : |u|≤x+z := by
    dsimp [u]
    apply abs_le.mpr
    constructor <;> linarith
  have hscaled : k*(A+B)≤|x-z+A|+k*(x+z+B) := by
    calc
      k*(A+B)=k*A+k*B := by ring
      _≤(|x-z+A|+k*|u|)+k*B := by nlinarith [hweighted]
      _≤|x-z+A|+k*(x+z)+k*B := by
        have hmul := mul_le_mul_of_nonneg_left hUZ hk0
        nlinarith [hmul]
      _=|x-z+A|+k*(x+z+B) := by ring
  have hvertical : 0≤(Real.sqrt 30/8)*(1-y) :=
    mul_nonneg (by positivity) (by linarith)
  have htotal : 1 < |x-z+A| + k*(x+z+B) + (Real.sqrt 30/8)*(1-y) := by
    calc
      1<k*(A+B) := hbase
      _≤|x-z+A| + k*(x+z+B) + (Real.sqrt 30/8)*(1-y) :=
        le_trans hscaled (le_add_of_nonneg_right hvertical)
  dsimp [A,B,k] at htotal ⊢
  linarith

 /-- The exact rigid placement for the five-point bridge candidate. The
material coordinates are `(station,h,g)`, with the entrance square represented
by `|h|+|g|≤1/sqrt(2)`. -/
noncomputable def mergedBridgeMaterialToWorld (station h g : ℝ) : OrourkeSofa.K4Point :=
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  ( -d*(D-1)+d*station+Real.sqrt 2*h/2+1/2-k*Real.sqrt 2*g/2,
    (1+k*station+Real.sqrt 2*d*g,
     1-d+d*station-Real.sqrt 2*h/2-1/2-k*Real.sqrt 2*g/2))

/-- The three columns used by the candidate pose form a positively oriented
orthonormal frame. -/
theorem merged_bridge_rotation_frame_orthonormal :
    let d : ℝ := Real.sqrt 30/16
    let k : ℝ := 7/8
    let s : ℝ := Real.sqrt 2
    let e : Vec := ![d,k,d]
    let h : Vec := ![s/2,0,-s/2]
    let g : Vec := ![-k*s/2,s*d,-k*s/2]
    dot e e=1 ∧ dot h h=1 ∧ dot g g=1 ∧
      dot e h=0 ∧ dot e g=0 ∧ dot h g=0 ∧ cross e h=g := by
  dsimp
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hs30 : (Real.sqrt 30)^2=30 := Real.sq_sqrt (by norm_num)
  have horth : (7/8 : ℝ)^2+2*(Real.sqrt 30/16)^2=1 := by
    nlinarith [hs30]
  simp [dot,cross]
  constructor
  · nlinarith [horth]
  constructor
  · nlinarith [hs2]
  constructor
  · nlinarith [hs2,horth]
  constructor
  · ring
  constructor
  · nlinarith [hs2]
  constructor
  · ring
  · constructor
    · ring
    · constructor <;> ring

/-- The normalized transverse tube gauge in world coordinates at this pose. -/
noncomputable def mergedBridgeTubeGauge (p : OrourkeSofa.K4Point) : ℝ :=
  |p.1-p.2.2+9*Real.sqrt 30/56|+
    |-(7/8)*(p.1+p.2.2+2*Real.sqrt 30/7-1)
      +(Real.sqrt 30/8)*(p.2.1-1)|

/-- The world tube gauge is exactly `sqrt(2)(|h|+|g|)` for the displayed
rigid frame. Thus material entrance-square membership implies gauge at most one. -/
theorem merged_bridge_material_to_world_gauge_identity (station h g : ℝ) :
    mergedBridgeTubeGauge (mergedBridgeMaterialToWorld station h g)
      = Real.sqrt 2*(|h|+|g|) := by
  let d : ℝ := Real.sqrt 30/16
  let k : ℝ := 7/8
  let D : ℝ := 32/7
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have horth : k^2+2*d^2=1 := by
    dsimp [k,d]
    have hs30 : (Real.sqrt 30)^2=30 := Real.sq_sqrt (by norm_num)
    nlinarith [hs30]
  have hH :
      (mergedBridgeMaterialToWorld station h g).1-
        (mergedBridgeMaterialToWorld station h g).2.2+d*(D-2)
        = Real.sqrt 2*h := by
    dsimp [mergedBridgeMaterialToWorld,d,k,D]
    ring
  have hG :
      -k*((mergedBridgeMaterialToWorld station h g).1+
        (mergedBridgeMaterialToWorld station h g).2.2+d*D-1)
        +2*d*((mergedBridgeMaterialToWorld station h g).2.1-1)
        = Real.sqrt 2*g := by
    dsimp [mergedBridgeMaterialToWorld,d,k,D]
    calc
      -(7/8)*((-(Real.sqrt 30/16)*(32/7-1)+(Real.sqrt 30/16)*station+
          Real.sqrt 2*h/2+1/2-(7/8)*Real.sqrt 2*g/2)+
          (1-Real.sqrt 30/16+(Real.sqrt 30/16)*station-
            Real.sqrt 2*h/2-1/2-(7/8)*Real.sqrt 2*g/2)+
          (Real.sqrt 30/16)*(32/7)-1)
          +(2*(Real.sqrt 30/16))*((1+(7/8)*station+
              Real.sqrt 2*(Real.sqrt 30/16)*g)-1)
          = Real.sqrt 2*((7/8)^2+2*(Real.sqrt 30/16)^2)*g := by ring
      _ = Real.sqrt 2*g := by rw [horth]; ring
  have hA : d*(D-2)=9*Real.sqrt 30/56 := by dsimp [d,D]; ring
  have hD' : d*D=2*Real.sqrt 30/7 := by dsimp [d,D]; ring
  have h2d : 2*d=Real.sqrt 30/8 := by dsimp [d]; ring
  have hH' : (mergedBridgeMaterialToWorld station h g).1-
      (mergedBridgeMaterialToWorld station h g).2.2+9*Real.sqrt 30/56
      = Real.sqrt 2*h := by rw [← hA]; exact hH
  have hG' : -(7/8)*((mergedBridgeMaterialToWorld station h g).1+
      (mergedBridgeMaterialToWorld station h g).2.2+2*Real.sqrt 30/7-1)
      +(Real.sqrt 30/8)*((mergedBridgeMaterialToWorld station h g).2.1-1)
      = Real.sqrt 2*g := by rw [← hD', ← h2d]; exact hG
  change |(mergedBridgeMaterialToWorld station h g).1-
      (mergedBridgeMaterialToWorld station h g).2.2+9*Real.sqrt 30/56|+
    |-(7/8)*((mergedBridgeMaterialToWorld station h g).1+
      (mergedBridgeMaterialToWorld station h g).2.2+2*Real.sqrt 30/7-1)
      +(Real.sqrt 30/8)*((mergedBridgeMaterialToWorld station h g).2.1-1)| = _
  rw [hH',hG']
  simp only [abs_mul, abs_of_pos hspos]
  ring

/-- The translated material diagonal endpoints land at the two strict wings of
the declared `K4` corridor. -/
theorem merged_bridge_marker_coordinates :
    mergedBridgeMaterialToWorld 0 (-1/Real.sqrt 2) 0 =
      (-(Real.sqrt 30/16)*(32/7-1),(1,1-Real.sqrt 30/16)) ∧
    mergedBridgeMaterialToWorld (32/7) (-1/Real.sqrt 2) 0 =
      (Real.sqrt 30/16,(5,1+(Real.sqrt 30/16)*(32/7-1))) := by
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · apply Prod.ext
    · dsimp [mergedBridgeMaterialToWorld]
      field_simp [ne_of_gt hspos]
      ring
    · apply Prod.ext
      · dsimp [mergedBridgeMaterialToWorld]
        norm_num
      · dsimp [mergedBridgeMaterialToWorld]
        field_simp [ne_of_gt hspos]
        ring
  · apply Prod.ext
    · dsimp [mergedBridgeMaterialToWorld]
      field_simp [ne_of_gt hspos]
      ring
    · apply Prod.ext
      · dsimp [mergedBridgeMaterialToWorld]
        field_simp [ne_of_gt hspos]
        ring
      · dsimp [mergedBridgeMaterialToWorld]
        field_simp [ne_of_gt hspos]
        ring

theorem merged_bridge_markers_are_strict_wings :
    mergedBridgeMaterialToWorld 0 (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4LowerStrictWing ∧
    mergedBridgeMaterialToWorld (32/7) (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4UpperStrictWing := by
  have hcoords := merged_bridge_marker_coordinates
  have hdpos : 0<Real.sqrt 30/16 := by positivity
  have hdlt : Real.sqrt 30/16<1 := by
    have hs30 : Real.sqrt 30<6 := by
      apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
      norm_num
    linarith
  have hspan : 0<Real.sqrt 30/16*(32/7-1) := mul_pos hdpos (by norm_num)
  constructor
  · rw [hcoords.1]
    simp only [OrourkeSofa.k4LowerStrictWing, Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
    refine ⟨?_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · nlinarith [hspan]
    · norm_num
    · norm_num
    · linarith
    · linarith
  · rw [hcoords.2]
    simp only [OrourkeSofa.k4UpperStrictWing, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
    refine ⟨⟨hdpos.le, hdlt.le⟩, ⟨⟨by norm_num, by norm_num⟩, by linarith⟩⟩

/-- On the lower/middle overlap of K4, the world tube gauge simplifies to the
scalar expression bounded by `merged_bridge_lower_hinge_misses_entry_tube`. -/
theorem merged_bridge_hinge_gauge_identity (x y z : ℝ)
    (hx0 : 0≤x) (hy1 : y≤1) (hz0 : 0≤z) :
    mergedBridgeTubeGauge (x,(y,z)) =
      |x-z+9*Real.sqrt 30/56|+
        (7/8)*(x+z+2*Real.sqrt 30/7-1)+(Real.sqrt 30/8)*(1-y) := by
  have hsqrt : 24/5<Real.sqrt 30 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hB : 0≤2*Real.sqrt 30/7-1 := by linarith [hsqrt]
  have hsum : 0≤x+z+(2*Real.sqrt 30/7-1) := by linarith
  have hvertical : 0≤Real.sqrt 30/8*(1-y) := mul_nonneg (by positivity) (by linarith)
  have hinner :
      -(7/8)*(x+z+2*Real.sqrt 30/7-1)+(Real.sqrt 30/8)*(y-1)≤0 := by
    have hpositive := add_nonneg
      (mul_nonneg (by norm_num : (0:ℝ)≤7/8) hsum) hvertical
    nlinarith
  change |x-z+9*Real.sqrt 30/56|+
    |-(7/8)*(x+z+2*Real.sqrt 30/7-1)+(Real.sqrt 30/8)*(y-1)| = _
  rw [abs_of_nonpos hinner]
  ring

/-- Every material point in the entrance square, transformed by the displayed
rigid frame and translation, satisfies the world tube gauge. -/
theorem merged_bridge_material_point_in_tube (station h g : ℝ)
    (hsquare : |h|+|g|≤1/Real.sqrt 2) :
    mergedBridgeTubeGauge (mergedBridgeMaterialToWorld station h g)≤1 := by
  rw [merged_bridge_material_to_world_gauge_identity]
  have hspos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc
    Real.sqrt 2*(|h|+|g|) ≤ Real.sqrt 2*(1/Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hsquare (Real.sqrt_nonneg _)
    _ = 1 := by field_simp [ne_of_gt hspos]

/-- In the declared K4 coordinates, a compact connected body that has one
point with `x < 0` and another with `x > 0` contains a point on the lower
hinge `x = 0`, with both transverse coordinates in `[0,1]`.

The proof makes the one-sided limit explicit: connectedness supplies points
whose first coordinates are `x₀/(n+1) < 0`; the corridor definition then
places every such point in the closed lower elbow. Compactness gives a
convergent subsequence, whose limit remains in that elbow and has `x = 0`. -/
theorem compact_connected_body_has_k4_lower_hinge_limit
    {body : Set OrourkeSofa.K4Point}
    (hcompact : IsCompact body) (hconnected : IsConnected body)
    (hcorridor : body ⊆ OrourkeSofa.k4CorridorRegion)
    {lower upper : OrourkeSofa.K4Point}
    (hlower : lower ∈ body) (hlowerX : lower.1 < 0)
    (hupper : upper ∈ body) (hupperX : 0 < upper.1) :
    ∃ point ∈ body, point.1 = 0 ∧
      0 ≤ point.2.1 ∧ point.2.1 ≤ 1 ∧
      0 ≤ point.2.2 ∧ point.2.2 ≤ 1 := by
  classical
  let xcoord : OrourkeSofa.K4Point → ℝ := fun point => point.1
  have hxcoord : ContinuousOn xcoord body := continuous_fst.continuousOn
  have hdenom (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have happroachInRange (n : ℕ) :
      lower.1 / ((n : ℝ) + 1) ∈ Set.Icc lower.1 upper.1 := by
    have hdenomGe : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.le_add_left 1 n
    have hratioPos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hratioLe : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (hdenom n)).2 hdenomGe
    have hlo : lower.1 ≤ lower.1 / ((n : ℝ) + 1) := by
      have hprod := mul_nonneg_of_nonpos_of_nonpos hlowerX.le
        (sub_nonpos.mpr hratioLe)
      calc
        lower.1 = lower.1 * 1 := by ring
        _ ≤ lower.1 * (1 / ((n : ℝ) + 1)) := by nlinarith
        _ = lower.1 / ((n : ℝ) + 1) := by ring
    have hnegative : lower.1 / ((n : ℝ) + 1) < 0 :=
      div_neg_of_neg_of_pos hlowerX (hdenom n)
    exact ⟨hlo, (lt_trans hnegative hupperX).le⟩
  have hpointsExist : ∀ n : ℕ, ∃ point ∈ body,
      xcoord point = lower.1 / ((n : ℝ) + 1) := by
    intro n
    have hvalue := hconnected.isPreconnected.intermediate_value
      hlower hupper hxcoord (happroachInRange n)
    rcases hvalue with ⟨point, hpoint, hcoord⟩
    exact ⟨point, hpoint, hcoord⟩
  let points : ℕ → OrourkeSofa.K4Point := fun n =>
    Classical.choose (hpointsExist n)
  have hpoints : ∀ n, points n ∈ body := fun n =>
    (Classical.choose_spec (hpointsExist n)).1
  have hcoordinates : ∀ n, (points n).1 = lower.1 / ((n : ℝ) + 1) := by
    intro n
    exact (Classical.choose_spec (hpointsExist n)).2
  have hcoordinateLimit :
      Filter.Tendsto (fun n : ℕ => lower.1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := lower.1)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hcompact.tendsto_subseq hpoints
  have hpointXLimit :
      Filter.Tendsto (fun n => (points (subsequence n)).1) Filter.atTop (nhds point.1) :=
    (continuous_fst.tendsto point).comp hpointLimit
  have hcoordinateSubsequenceLimit :
      Filter.Tendsto (fun n => lower.1 / ((subsequence n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
    have hsubsequenceTop : Filter.Tendsto subsequence Filter.atTop Filter.atTop :=
      hsubsequence.tendsto_atTop
    exact hcoordinateLimit.comp hsubsequenceTop
  have hpointX : point.1 = 0 := tendsto_nhds_unique hpointXLimit (by
    convert hcoordinateSubsequenceLimit using 1
    funext n
    rw [hcoordinates (subsequence n)])
  have hpointsInLowerElbow : ∀ n, points n ∈ OrourkeSofa.k4LowerClosure := by
    intro n
    have hpointCorridor := hcorridor (hpoints n)
    have hxnegative : (points n).1 < 0 := by
      rw [hcoordinates n]
      exact div_neg_of_neg_of_pos hlowerX (hdenom n)
    change (points n ∈ OrourkeSofa.k4LowerClosure ∪ OrourkeSofa.k4CoreRegion) ∨
      points n ∈ OrourkeSofa.k4UpperClosure at hpointCorridor
    rcases hpointCorridor with hleft | hupperCorridor
    · rcases hleft with hlowerCorridor | hcore
      · exact hlowerCorridor
      · have hxnonneg : 0 ≤ (points n).1 := (Set.mem_Icc.mp hcore.1).1
        linarith
    · have hxnonneg : 0 ≤ (points n).1 := (Set.mem_Icc.mp hupperCorridor.1).1
      linarith
  have hclosedLower : IsClosed OrourkeSofa.k4LowerClosure :=
    isClosed_Iic.prod (isClosed_Icc.prod isClosed_Icc)
  have hpointLower : point ∈ OrourkeSofa.k4LowerClosure :=
    hclosedLower.mem_of_tendsto hpointLimit
      (Filter.Eventually.of_forall fun n => hpointsInLowerElbow (subsequence n))
  have hcoords :
      point.1 ≤ 0 ∧ 0 ≤ point.2.1 ∧ point.2.1 ≤ 1 ∧
        0 ≤ point.2.2 ∧ point.2.2 ≤ 1 := by
    change point.1 ∈ Set.Iic (0 : ℝ) ∧
      point.2 ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) at hpointLower
    rcases hpointLower with ⟨hx, hpair⟩
    have htransverse := Set.mem_prod.mp hpair
    have hy := Set.mem_Icc.mp htransverse.1
    have hz := Set.mem_Icc.mp htransverse.2
    exact ⟨Set.mem_Iic.mp hx, hy.1, hy.2, hz.1, hz.2⟩
  refine ⟨point, hpoint, hpointX, hcoords.2.1, hcoords.2.2.1,
    hcoords.2.2.2.1, hcoords.2.2.2.2⟩

/-- No compact connected body in the exact five-point bridge pose can extend
the marked strict wings while staying in the entrance square tube. The
topological step is explicit: connectedness supplies points with first
coordinates tending to zero from below, and compactness gives a lower-hinge
limit point. The checked tube gauge excludes that point. This conclusion is
specific to this pose and translation. -/
theorem no_connected_extension_of_merged_bridge
    {body : Set OrourkeSofa.K4Point}
    (hcompact : IsCompact body) (hconnected : IsConnected body)
    (hcorridor : body⊆OrourkeSofa.k4CorridorRegion)
    (hentrance : ∀ p∈body, ∃ station u v,
      p=mergedBridgeMaterialToWorld station ((u-v)/Real.sqrt 2) ((u+v)/Real.sqrt 2) ∧
        -(1/2 : ℝ)≤u ∧ u≤1/2 ∧ -(1/2 : ℝ)≤v ∧ v≤1/2)
    (hlower : mergedBridgeMaterialToWorld 0 (-1/Real.sqrt 2) 0∈body)
    (hupper : mergedBridgeMaterialToWorld (32/7) (-1/Real.sqrt 2) 0∈body) :
    False := by
  have hmarkers := merged_bridge_marker_coordinates
  have hlowerX :
      (mergedBridgeMaterialToWorld 0 (-1/Real.sqrt 2) 0).1 < 0 := by
    rw [hmarkers.1]
    have hspos : 0 < Real.sqrt 30 / 16 := by positivity
    have hspan : 0 < (32 / 7 : ℝ) - 1 := by norm_num
    nlinarith [mul_pos hspos hspan]
  have hupperX :
      0 < (mergedBridgeMaterialToWorld (32/7) (-1/Real.sqrt 2) 0).1 := by
    rw [hmarkers.2]
    positivity
  obtain ⟨a, ha, haX, haY0, haY1, haZ0, haZ1⟩ :=
    compact_connected_body_has_k4_lower_hinge_limit
      hcompact hconnected hcorridor hlower hlowerX hupper hupperX
  have hTubeA : mergedBridgeTubeGauge a≤1 := by
    rcases hentrance a ha with ⟨station,u,v,hpose,hu0,hu1,hv0,hv1⟩
    rw [hpose]
    exact merged_bridge_material_point_in_tube station
      ((u-v)/Real.sqrt 2) ((u+v)/Real.sqrt 2)
      (centered_entrance_square_diagonal_bound u v hu0 hu1 hv0 hv1)
  have hGauge := merged_bridge_hinge_gauge_identity a.1 a.2.1 a.2.2
    (by rw [haX])
    haY1 haZ0
  rw [hGauge] at hTubeA
  have hMiss := merged_bridge_lower_hinge_misses_entry_tube
    a.1 a.2.1 a.2.2 (by rw [haX]) haY1 haZ0
  linarith

#print axioms mass_split
#print axioms negative_cut
#print axioms torque_term
#print axioms opposite_torque
#print axioms stationary_mass_and_slope
#print axioms stationary_left_slope
#print axioms axial_cover_budget
#print axioms axial_cover_count
#print axioms endpoint_chain_count_four
#print axioms endpoint_chain_count_five
#print axioms chevron_axial_margins
#print axioms anchored_contact_station
#print axioms adjacent_contact_transverse_budget
#print axioms four_edge_support_constants
#print axioms square_projection_bounds
#print axioms centered_entrance_square_diagonal_bound
#print axioms support_transition_no_unit_witness
#print axioms edge3_support_gives_transverse_bound
#print axioms edge3_raw_support_normalizes
#print axioms edge3_global_support_to_raw_bound
#print axioms support_transition_frame_coordinates
#print axioms support_transition_extra_point_excluded
#print axioms merged_chain_no_unit_transverse_witness
#print axioms merged_edge_first_point_signs
#print axioms merged_edge_direction_xi_nonpositive
#print axioms merged_upper_edge_extra_point_excluded
#print axioms merged_three_edge_candidate_constants
#print axioms merged_three_edge_middle_support_values
#print axioms two_edge_chain_normals_exist
#print axioms two_edge_chain_support_order
#print axioms two_edge_chain_cost_fits_bridge_budget
#print axioms merged_bridge_lower_hinge_misses_entry_tube
#print axioms symmetric_bridge_hinge_gauge_lower_bound
#print axioms symmetric_bridge_hinge_threshold
#print axioms symmetric_bridge_hinge_threshold_iff_polynomial
#print axioms symmetric_bridge_hinge_polynomial_sign_bracket
#print axioms symmetric_bridge_hinge_polynomial_strictly_decreasing
#print axioms symmetric_bridge_hinge_critical_root_unique
#print axioms symmetric_bridge_no_lower_hinge_point
#print axioms symmetric_bridge_low_pitch_band_no_hinge_point
#print axioms symmetric_bridge_high_pitch_hinge_witness
#print axioms symmetric_bridge_cubic_nonpositive_has_hinge_witness
#print axioms merged_bridge_material_to_world_gauge_identity
#print axioms merged_bridge_rotation_frame_orthonormal
#print axioms merged_bridge_marker_coordinates
#print axioms merged_bridge_markers_are_strict_wings
#print axioms symmetric_offset_bridge_static_centerline
#print axioms merged_bridge_hinge_gauge_identity
#print axioms merged_bridge_material_point_in_tube
#print axioms compact_connected_body_has_k4_lower_hinge_limit
#print axioms no_connected_extension_of_merged_bridge
#print axioms aligned_support_step_stops
#print axioms supported_chain_witness_constants

/- The nonsymmetric bridge family and one explicit rational witness pose.
   The material axis is `e = (d1,k,d2)`, the material diagonal directions are
   `w_h = (d2,0,-d1)/s` and `w_g = (-k*d1,s,-k*d2)/s` with `s = sqrt(d1^2+d2^2)`,
   and the base point is `(nonsymmetricBridgeBaseX d1 d2 D, 1, z0)`. The three
   marked support points are the material corners at stations `0`, `D` and
   `D-1`. For `d1 = d2 = d` and `z0 = 1/2 - d` this is the symmetric family of
   `BridgeConnected.lean`. -/

/-- Base abscissa of the nonsymmetric bridge family. The pose is normalized so
that the material corner at station `D-1` with `h = 1/sqrt 2` lies on the
outer core wall `x = 1`. -/
noncomputable def nonsymmetricBridgeBaseX (d1 d2 D : ℝ) : ℝ :=
  1 - d1*(D-1) - d2/(Real.sqrt 2 * Real.sqrt (d1^2+d2^2))

/-- The nonsymmetric bridge family. The material axis is `e = (d1,k,d2)`, the
material diagonal directions are `w_h = (d2,0,-d1)/s` and
`w_g = (-k*d1,s,-k*d2)/s` with `s = sqrt(d1^2+d2^2)`, and the base point is
`(nonsymmetricBridgeBaseX d1 d2 D, 1, z0)`. For `d1 = d2 = d` and
`z0 = 1/2 - d` this is the symmetric family of `BridgeConnected.lean`. -/
noncomputable def nonsymmetricBridgeMaterialToWorld
    (d1 d2 k D z0 station h g : ℝ) : OrourkeSofa.K4Point :=
  let s : ℝ := Real.sqrt (d1^2+d2^2)
  ( nonsymmetricBridgeBaseX d1 d2 D + d1*station + (d2/s)*h - (k*d1/s)*g,
    (1 + k*station + s*g,
     z0 + d2*station - (d1/s)*h - (k*d2/s)*g))

/-- The world gauge of the transported entrance square tube of that family. In
material coordinates it is `sqrt 2 * (|h| + |g|)`. -/
noncomputable def nonsymmetricBridgeTubeGauge
    (d1 d2 k D z0 : ℝ) (p : OrourkeSofa.K4Point) : ℝ :=
  let s : ℝ := Real.sqrt (d1^2+d2^2)
  |(Real.sqrt 2 / s) * (d2*(p.1 - nonsymmetricBridgeBaseX d1 d2 D)
      - d1*(p.2.2 - z0))|
    + |(Real.sqrt 2 / s) * (-k*d1*(p.1 - nonsymmetricBridgeBaseX d1 d2 D)
      + s^2*(p.2.1 - 1) - k*d2*(p.2.2 - z0))|

/-- The explicit rational nonsymmetric witness pose. -/
noncomputable def nonsymmetricWitnessD1 : ℝ := 117/445
noncomputable def nonsymmetricWitnessD2 : ℝ := 156/445
noncomputable def nonsymmetricWitnessK : ℝ := 80/89
noncomputable def nonsymmetricWitnessD : ℝ := 89/20
noncomputable def nonsymmetricWitnessZ0 : ℝ := 1/12

theorem nonsymmetric_witness_unit_axis :
    nonsymmetricWitnessK^2 + nonsymmetricWitnessD1^2 + nonsymmetricWitnessD2^2 = 1 ∧
    nonsymmetricWitnessK * nonsymmetricWitnessD = 4 := by
  norm_num [nonsymmetricWitnessK, nonsymmetricWitnessD1, nonsymmetricWitnessD2,
    nonsymmetricWitnessD]

theorem nonsymmetric_witness_transverse_norm :
    Real.sqrt (nonsymmetricWitnessD1^2 + nonsymmetricWitnessD2^2) = 39/89 := by
  have h : nonsymmetricWitnessD1^2 + nonsymmetricWitnessD2^2 = (39/89)^2 := by
    norm_num [nonsymmetricWitnessD1, nonsymmetricWitnessD2]
  rw [h]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_two_lower_bound : (1414 : ℝ)/1000 < Real.sqrt 2 := by
  apply (Real.lt_sqrt (by norm_num)).2
  norm_num

theorem sqrt_two_upper_bound : Real.sqrt 2 < (1415 : ℝ)/1000 := by
  apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
  norm_num

theorem nonsymmetric_witness_base_x :
    nonsymmetricBridgeBaseX nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessD = 827/8900 - (2/5) * Real.sqrt 2 := by
  unfold nonsymmetricBridgeBaseX
  rw [nonsymmetric_witness_transverse_norm]
  dsimp [nonsymmetricWitnessD1, nonsymmetricWitnessD2, nonsymmetricWitnessD]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hinv : (156/445 : ℝ)/(Real.sqrt 2 * (39/89)) = (2/5) * Real.sqrt 2 := by
    field_simp [h2]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hinv]
  ring

theorem nonsymmetric_witness_d2_over_s_pos :
    ((156/445 : ℝ)/(39/89)) * (1/Real.sqrt 2) = (2/5)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_d1_over_s_pos :
    ((117/445 : ℝ)/(39/89)) * (1/Real.sqrt 2) = (3/10)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_d2_over_s_neg :
    ((156/445 : ℝ)/(39/89)) * (-1/Real.sqrt 2) = -(2/5)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_d1_over_s_neg :
    ((117/445 : ℝ)/(39/89)) * (-1/Real.sqrt 2) = -(3/10)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_lower_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      0 (-1/Real.sqrt 2) 0 =
      (827/8900 - (4/5)*Real.sqrt 2, (1, 1/12 + (3/10)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_transverse_norm, nonsymmetric_witness_base_x]
  dsimp [nonsymmetricWitnessD1, nonsymmetricWitnessD2, nonsymmetricWitnessK,
    nonsymmetricWitnessD, nonsymmetricWitnessZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_d2_over_s_neg]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_d1_over_s_neg]
      ring

theorem nonsymmetric_witness_upper_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      nonsymmetricWitnessD (-1/Real.sqrt 2) 0 =
      (562/445 - (4/5)*Real.sqrt 2, (5, 493/300 + (3/10)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_transverse_norm, nonsymmetric_witness_base_x]
  dsimp [nonsymmetricWitnessD1, nonsymmetricWitnessD2, nonsymmetricWitnessK,
    nonsymmetricWitnessD, nonsymmetricWitnessZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_d2_over_s_neg]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_d1_over_s_neg]
      ring

theorem nonsymmetric_witness_middle_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      (nonsymmetricWitnessD - 1) (1/Real.sqrt 2) 0 =
      (1, (365/89, 34517/26700 - (3/10)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_transverse_norm, nonsymmetric_witness_base_x]
  dsimp [nonsymmetricWitnessD1, nonsymmetricWitnessD2, nonsymmetricWitnessK,
    nonsymmetricWitnessD, nonsymmetricWitnessZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_d2_over_s_pos]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_d1_over_s_pos]
      ring

theorem nonsymmetric_witness_markers_in_regions :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      0 (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4LowerStrictWing ∧
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      nonsymmetricWitnessD (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4UpperStrictWing ∧
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0
      (nonsymmetricWitnessD - 1) (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CoreRegion := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nonsymmetric_witness_lower_marker]
    simp only [OrourkeSofa.k4LowerStrictWing, Set.mem_prod, Set.mem_Iio,
      Set.mem_Icc]
    refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_upper_bound]
  · rw [nonsymmetric_witness_upper_marker]
    simp only [OrourkeSofa.k4UpperStrictWing, Set.mem_prod, Set.mem_Icc,
      Set.mem_Ioi]
    refine ⟨⟨?_, ?_⟩, ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
    · linarith [sqrt_two_upper_bound]
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_lower_bound]
  · rw [nonsymmetric_witness_middle_marker]
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [sqrt_two_upper_bound]
    · linarith [sqrt_two_lower_bound]

theorem nonsymmetric_witness_wall_point_in_tube :
    nonsymmetricBridgeTubeGauge nonsymmetricWitnessD1 nonsymmetricWitnessD2
      nonsymmetricWitnessK nonsymmetricWitnessD nonsymmetricWitnessZ0 (0, (1, 0)) ≤ 1 := by
  unfold nonsymmetricBridgeTubeGauge
  rw [nonsymmetric_witness_transverse_norm, nonsymmetric_witness_base_x]
  dsimp [nonsymmetricWitnessD1, nonsymmetricWitnessD2, nonsymmetricWitnessK,
    nonsymmetricWitnessD, nonsymmetricWitnessZ0]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL1 : Real.sqrt 2 / (39/89) *
      ((156/445) * (0 - (827/8900 - (2/5)*Real.sqrt 2)) - (117/445) * (0 - 1/12))
      = 16/25 - (1083/44500)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  have hL2 : Real.sqrt 2 / (39/89) *
      (-(80/89) * (117/445) * (0 - (827/8900 - (2/5)*Real.sqrt 2)) +
        (39/89)^2 * (1 - 1) - (80/89) * (156/445) * (0 - 1/12))
      = -(192/445) + (65372/594075)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  rw [hL1, hL2]
  have hs1 : 0 ≤ 16/25 - (1083/44500)*Real.sqrt 2 := by
    linarith [sqrt_two_upper_bound]
  have hs2 : -(192/445) + (65372/594075)*Real.sqrt 2 ≤ 0 := by
    linarith [sqrt_two_upper_bound]
  rw [abs_of_nonneg hs1, abs_of_nonpos hs2]
  linarith [sqrt_two_lower_bound]

/-- The nonsymmetric hinge threshold carries no extra factor `1/k`: for
positive `k`,
`max (k*d2) d1 / (sqrt 2 * s * k) = max d2 (d1/k) / (sqrt 2 * s)`.
This is the algebraic step that converts the margin
`sqrt 2 * s * k * X / max (k*d2) d1` into a threshold for `X`. -/
theorem nonsymmetric_threshold_equivalence (d1 d2 k s : ℝ) (hk : 0 < k) :
    max (k*d2) d1 / (Real.sqrt 2 * s * k) = max d2 (d1/k) / (Real.sqrt 2 * s) := by
  have hkd : (k*d2)/k = d2 := by field_simp [ne_of_gt hk]
  have hmax : max (k*d2) d1 / k = max d2 (d1/k) := by
    rcases le_total (k*d2) d1 with h | h
    · have h' : d2 ≤ d1/k := by
        rw [le_div_iff₀ hk]
        linarith
      rw [max_eq_right h, max_eq_right h']
    · have h' : d1/k ≤ d2 := by
        rw [div_le_iff₀ hk]
        linarith
      rw [max_eq_left h, max_eq_left h', hkd]
  calc
    max (k*d2) d1 / (Real.sqrt 2 * s * k)
        = max (k*d2) d1 / (k * (Real.sqrt 2 * s)) := by
            congr 1
            ring
    _ = (max (k*d2) d1 / k) / (Real.sqrt 2 * s) := by rw [div_div]
    _ = max d2 (d1/k) / (Real.sqrt 2 * s) := by rw [hmax]

#print axioms nonsymmetric_threshold_equivalence
#print axioms nonsymmetric_witness_unit_axis
#print axioms nonsymmetric_witness_transverse_norm
#print axioms sqrt_two_lower_bound
#print axioms sqrt_two_upper_bound
#print axioms nonsymmetric_witness_base_x
#print axioms nonsymmetric_witness_d2_over_s_pos
#print axioms nonsymmetric_witness_d1_over_s_pos
#print axioms nonsymmetric_witness_d2_over_s_neg
#print axioms nonsymmetric_witness_d1_over_s_neg
#print axioms nonsymmetric_witness_lower_marker
#print axioms nonsymmetric_witness_upper_marker
#print axioms nonsymmetric_witness_middle_marker
#print axioms nonsymmetric_witness_markers_in_regions
#print axioms nonsymmetric_witness_wall_point_in_tube

/- The second rational nonsymmetric witness pose, with material axis
   `e = (760/3281, 15/17, 1344/3281)` and `z0 = -1/10`. Its upper marker is
   within 6.1e-4 of the hinge plane, so the sign of that coordinate needs the
   tighter bound `sqrt 2 < 99/70`. -/

noncomputable def nonsymmetricWitnessBD1 : ℝ := 760/3281
noncomputable def nonsymmetricWitnessBD2 : ℝ := 1344/3281
noncomputable def nonsymmetricWitnessBK : ℝ := 15/17
noncomputable def nonsymmetricWitnessBD : ℝ := 68/15
noncomputable def nonsymmetricWitnessBZ0 : ℝ := -1/10

theorem nonsymmetric_witness_b_unit_axis :
    nonsymmetricWitnessBK^2 + nonsymmetricWitnessBD1^2 + nonsymmetricWitnessBD2^2 = 1 ∧
    nonsymmetricWitnessBK * nonsymmetricWitnessBD = 4 := by
  norm_num [nonsymmetricWitnessBK, nonsymmetricWitnessBD1, nonsymmetricWitnessBD2,
    nonsymmetricWitnessBD]

theorem nonsymmetric_witness_b_transverse_norm :
    Real.sqrt (nonsymmetricWitnessBD1^2 + nonsymmetricWitnessBD2^2) = 8/17 := by
  have h : nonsymmetricWitnessBD1^2 + nonsymmetricWitnessBD2^2 = (8/17)^2 := by
    norm_num [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2]
  rw [h]
  exact Real.sqrt_sq (by norm_num)

theorem sqrt_two_lt_ninety_nine_seventieths : Real.sqrt 2 < (99 : ℝ)/70 := by
  apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
  norm_num

theorem nonsymmetric_witness_b_d2_over_s_pos :
    ((1344/3281 : ℝ)/(8/17)) * (1/Real.sqrt 2) = (84/193)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_b_d1_over_s_pos :
    ((760/3281 : ℝ)/(8/17)) * (1/Real.sqrt 2) = (95/386)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_b_d2_over_s_neg :
    ((1344/3281 : ℝ)/(8/17)) * (-1/Real.sqrt 2) = -(84/193)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_b_d1_over_s_neg :
    ((760/3281 : ℝ)/(8/17)) * (-1/Real.sqrt 2) = -(95/386)*Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  field_simp [h2]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem nonsymmetric_witness_b_base_x :
    nonsymmetricBridgeBaseX nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBD = 1787/9843 - (84/193) * Real.sqrt 2 := by
  unfold nonsymmetricBridgeBaseX
  rw [nonsymmetric_witness_b_transverse_norm]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBD]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hinv : (1344/3281 : ℝ)/(Real.sqrt 2 * (8/17)) = (84/193) * Real.sqrt 2 := by
    field_simp [h2]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hinv]
  ring

theorem nonsymmetric_witness_b_lower_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      0 (-1/Real.sqrt 2) 0 =
      (1787/9843 - (168/193)*Real.sqrt 2, (1, -1/10 + (95/386)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_b_transverse_norm, nonsymmetric_witness_b_base_x]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBK,
    nonsymmetricWitnessBD, nonsymmetricWitnessBZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_b_d2_over_s_neg]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_b_d1_over_s_neg]
      ring

theorem nonsymmetric_witness_b_upper_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      nonsymmetricWitnessBD (-1/Real.sqrt 2) 0 =
      (4041/3281 - (168/193)*Real.sqrt 2, (5, 3391/1930 + (95/386)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_b_transverse_norm, nonsymmetric_witness_b_base_x]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBK,
    nonsymmetricWitnessBD, nonsymmetricWitnessBZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_b_d2_over_s_neg]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_b_d1_over_s_neg]
      ring

theorem nonsymmetric_witness_b_middle_marker :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      (nonsymmetricWitnessBD - 1) (1/Real.sqrt 2) 0 =
      (1, (70/17, 44207/32810 - (95/386)*Real.sqrt 2)) := by
  unfold nonsymmetricBridgeMaterialToWorld
  rw [nonsymmetric_witness_b_transverse_norm, nonsymmetric_witness_b_base_x]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBK,
    nonsymmetricWitnessBD, nonsymmetricWitnessBZ0]
  apply Prod.ext
  · simp only [nonsymmetric_witness_b_d2_over_s_pos]
    ring
  · apply Prod.ext
    · ring
    · simp only [nonsymmetric_witness_b_d1_over_s_pos]
      ring

theorem nonsymmetric_witness_b_markers_in_regions :
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      0 (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4LowerStrictWing ∧
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      nonsymmetricWitnessBD (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4UpperStrictWing ∧
    nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      (nonsymmetricWitnessBD - 1) (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CoreRegion := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nonsymmetric_witness_b_lower_marker]
    simp only [OrourkeSofa.k4LowerStrictWing, Set.mem_prod, Set.mem_Iio,
      Set.mem_Icc]
    refine ⟨?_, ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_upper_bound]
  · rw [nonsymmetric_witness_b_upper_marker]
    simp only [OrourkeSofa.k4UpperStrictWing, Set.mem_prod, Set.mem_Icc,
      Set.mem_Ioi]
    refine ⟨⟨?_, ?_⟩, ⟨⟨by norm_num, by norm_num⟩, ?_⟩⟩
    · linarith [sqrt_two_lt_ninety_nine_seventieths]
    · linarith [sqrt_two_lower_bound]
    · linarith [sqrt_two_lower_bound]
  · rw [nonsymmetric_witness_b_middle_marker]
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩⟩
    · linarith [sqrt_two_upper_bound]
    · linarith [sqrt_two_lower_bound]

theorem nonsymmetric_witness_b_wall_point_in_tube :
    nonsymmetricBridgeTubeGauge nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0
      (0, (1, 0)) ≤ 1 := by
  unfold nonsymmetricBridgeTubeGauge
  rw [nonsymmetric_witness_b_transverse_norm, nonsymmetric_witness_b_base_x]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBK,
    nonsymmetricWitnessBD, nonsymmetricWitnessBZ0]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL1 : Real.sqrt 2 / (8/17) *
      ((1344/3281) * (0 - (1787/9843 - (84/193)*Real.sqrt 2)) -
        (760/3281) * (0 - -1/10))
      = 28224/37249 - (262483/1266466)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  have hL2 : Real.sqrt 2 / (8/17) *
      (-(15/17) * (760/3281) * (0 - (1787/9843 - (84/193)*Real.sqrt 2)) +
        (8/17)^2 * (1 - 1) - (15/17) * (1344/3281) * (0 - -1/10))
      = -(239400/633233) + (22013/10764961)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  rw [hL1, hL2]
  have hs1 : 0 ≤ 28224/37249 - (262483/1266466)*Real.sqrt 2 := by
    linarith [sqrt_two_upper_bound]
  have hs2 : -(239400/633233) + (22013/10764961)*Real.sqrt 2 ≤ 0 := by
    linarith [sqrt_two_upper_bound]
  rw [abs_of_nonneg hs1, abs_of_nonpos hs2]
  linarith [sqrt_two_lower_bound]

theorem sqrt_two_gt_hundred_forty_ninety_ninths : (140 : ℝ)/99 < Real.sqrt 2 := by
  apply (Real.lt_sqrt (by norm_num)).2
  norm_num

/-- The two absolute-value arguments of the witness gauge at the wall point
`(0,1,0)` have the displayed signs: the first form `A` is nonnegative and the
second form `B` is nonpositive. -/
theorem nonsymmetric_witness_b_form_signs :
    0 ≤ 28224/37249 - (262483/1266466)*Real.sqrt 2 ∧
      -(239400/633233) + (22013/10764961)*Real.sqrt 2 ≤ 0 := by
  refine ⟨?_, ?_⟩ <;> linarith [sqrt_two_upper_bound]

/-- Exact closed form of the witness gauge at the wall point `(0,1,0)`:
`719208/633233 - (4506237/21529922) sqrt 2`. -/
theorem nonsymmetric_witness_b_gauge_closed_form :
    nonsymmetricBridgeTubeGauge nonsymmetricWitnessBD1 nonsymmetricWitnessBD2
      nonsymmetricWitnessBK nonsymmetricWitnessBD nonsymmetricWitnessBZ0 (0, (1, 0))
      = 719208/633233 - (4506237/21529922)*Real.sqrt 2 := by
  unfold nonsymmetricBridgeTubeGauge
  rw [nonsymmetric_witness_b_transverse_norm, nonsymmetric_witness_b_base_x]
  dsimp [nonsymmetricWitnessBD1, nonsymmetricWitnessBD2, nonsymmetricWitnessBK,
    nonsymmetricWitnessBD, nonsymmetricWitnessBZ0]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hL1 : Real.sqrt 2 / (8/17) *
      ((1344/3281) * (0 - (1787/9843 - (84/193)*Real.sqrt 2)) -
        (760/3281) * (0 - -1/10))
      = 28224/37249 - (262483/1266466)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  have hL2 : Real.sqrt 2 / (8/17) *
      (-(15/17) * (760/3281) * (0 - (1787/9843 - (84/193)*Real.sqrt 2)) +
        (8/17)^2 * (1 - 1) - (15/17) * (1344/3281) * (0 - -1/10))
      = -(239400/633233) + (22013/10764961)*Real.sqrt 2 := by
    field_simp [h2]
    ring_nf
    rw [hsq]
    ring
  rw [hL1, hL2]
  rcases nonsymmetric_witness_b_form_signs with ⟨hs1, hs2⟩
  rw [abs_of_nonneg hs1, abs_of_nonpos hs2]
  ring

/-- Strict rational margins of the witness pose, certified by
`140/99 < sqrt 2 < 99/70`. -/
theorem nonsymmetric_witness_b_strict_margins :
    9/16405 < 4041/3281 - (168/193)*Real.sqrt 2 ∧
      44207/32810 - (95/386)*Real.sqrt 2 < 1 - 2197/3248190 ∧
      719208/633233 - (4506237/21529922)*Real.sqrt 2 <
        1 - 18971185/118414571 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith [sqrt_two_lt_ninety_nine_seventieths]
  · linarith [sqrt_two_gt_hundred_forty_ninety_ninths]
  · linarith [sqrt_two_gt_hundred_forty_ninety_ninths]

#print axioms sqrt_two_gt_hundred_forty_ninety_ninths
#print axioms nonsymmetric_witness_b_form_signs
#print axioms nonsymmetric_witness_b_gauge_closed_form
#print axioms nonsymmetric_witness_b_strict_margins
#print axioms nonsymmetric_witness_b_unit_axis
#print axioms nonsymmetric_witness_b_transverse_norm
#print axioms sqrt_two_lt_ninety_nine_seventieths
#print axioms nonsymmetric_witness_b_d2_over_s_pos
#print axioms nonsymmetric_witness_b_d1_over_s_pos
#print axioms nonsymmetric_witness_b_d2_over_s_neg
#print axioms nonsymmetric_witness_b_d1_over_s_neg
#print axioms nonsymmetric_witness_b_base_x
#print axioms nonsymmetric_witness_b_lower_marker
#print axioms nonsymmetric_witness_b_upper_marker
#print axioms nonsymmetric_witness_b_middle_marker
#print axioms nonsymmetric_witness_b_markers_in_regions
#print axioms nonsymmetric_witness_b_wall_point_in_tube

/-- Reconstruction of a world displacement from its projections on the material
frame `(e,w_h,w_g)`. The hypotheses are `s ≠ 0`, `s^2 = d1^2+d2^2` and the
unit-axis identity `k^2+d1^2+d2^2 = 1`. -/
theorem nonsymmetric_frame_reconstruction
    (d1 d2 k s dx dy dz : ℝ) (hs : s ≠ 0) (hs2 : s^2 = d1^2 + d2^2)
    (hunit : k^2 + d1^2 + d2^2 = 1) :
    d1*(d1*dx + k*dy + d2*dz) + (d2/s)*((d2*dx - d1*dz)/s)
        - (k*d1/s)*((-k*d1*dx + s^2*dy - k*d2*dz)/s) = dx ∧
      k*(d1*dx + k*dy + d2*dz) + s*((-k*d1*dx + s^2*dy - k*d2*dz)/s) = dy ∧
      d2*(d1*dx + k*dy + d2*dz) - (d1/s)*((d2*dx - d1*dz)/s)
        - (k*d2/s)*((-k*d1*dx + s^2*dy - k*d2*dz)/s) = dz := by
  have hk : k^2 = 1 - d1^2 - d2^2 := by linarith [hunit]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hs]
    ring_nf
    rw [hs2, hk]
    ring
  · field_simp [hs]
    ring_nf
    rw [hs2, hk]
    ring
  · field_simp [hs]
    ring_nf
    rw [hs2, hk]
    ring

/-- The world gauge is a membership test for the transported entrance square
tube: if the gauge of a world point is at most one, then that point is the image
of a material point with `|h| + |g| ≤ 1/sqrt 2`. -/
theorem nonsymmetric_gauge_le_one_is_material_point
    (d1 d2 k D z0 : ℝ) (p : OrourkeSofa.K4Point)
    (hs : Real.sqrt (d1^2+d2^2) ≠ 0)
    (hunit : k^2 + d1^2 + d2^2 = 1)
    (hgauge : nonsymmetricBridgeTubeGauge d1 d2 k D z0 p ≤ 1) :
    ∃ station h g,
      p = nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g ∧
      |h| + |g| ≤ 1 / Real.sqrt 2 := by
  let dx : ℝ := p.1 - nonsymmetricBridgeBaseX d1 d2 D
  let dy : ℝ := p.2.1 - 1
  let dz : ℝ := p.2.2 - z0
  let station : ℝ := d1*dx + k*dy + d2*dz
  let h : ℝ := (d2*dx - d1*dz)/Real.sqrt (d1^2+d2^2)
  let g : ℝ := (-k*d1*dx + (Real.sqrt (d1^2+d2^2))^2*dy - k*d2*dz)
      /Real.sqrt (d1^2+d2^2)
  have hs2 : (Real.sqrt (d1^2+d2^2))^2 = d1^2 + d2^2 := Real.sq_sqrt (by positivity)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA : (Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
      * (d2*(p.1 - nonsymmetricBridgeBaseX d1 d2 D) - d1*(p.2.2 - z0))
      = Real.sqrt 2 * h := by
    dsimp [h, dx, dz]
    field_simp [hs]
  have hB : (Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
      * (-k*d1*(p.1 - nonsymmetricBridgeBaseX d1 d2 D)
        + (Real.sqrt (d1^2+d2^2))^2*(p.2.1 - 1) - k*d2*(p.2.2 - z0))
      = Real.sqrt 2 * g := by
    dsimp [g, dx, dy, dz]
    field_simp [hs]
  have hGaugeEq : nonsymmetricBridgeTubeGauge d1 d2 k D z0 p
      = Real.sqrt 2 * (|h| + |g|) := by
    unfold nonsymmetricBridgeTubeGauge
    show |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
          * (d2*(p.1 - nonsymmetricBridgeBaseX d1 d2 D) - d1*(p.2.2 - z0))|
        + |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
          * (-k*d1*(p.1 - nonsymmetricBridgeBaseX d1 d2 D)
            + (Real.sqrt (d1^2+d2^2))^2*(p.2.1 - 1) - k*d2*(p.2.2 - z0))|
        = Real.sqrt 2 * (|h| + |g|)
    rw [hA, hB]
    simp only [abs_mul, abs_of_pos hsqrt]
    ring
  have hsum : |h| + |g| ≤ 1 / Real.sqrt 2 := by
    have h1 : Real.sqrt 2 * (|h| + |g|) ≤ 1 := by linarith [hgauge, hGaugeEq]
    rw [le_div_iff₀ hsqrt]
    linarith [h1]
  refine ⟨station, h, g, ?_, hsum⟩
  have hrec := nonsymmetric_frame_reconstruction d1 d2 k (Real.sqrt (d1^2+d2^2))
    dx dy dz hs hs2 hunit
  rcases hrec with ⟨hx, hy, hz⟩
  apply Prod.ext
  · dsimp [nonsymmetricBridgeMaterialToWorld, station, h, g]
    have hdx : dx = p.1 - nonsymmetricBridgeBaseX d1 d2 D := rfl
    linarith [hx, hdx]
  · apply Prod.ext
    · dsimp [nonsymmetricBridgeMaterialToWorld, station, h, g]
      have hdy : dy = p.2.1 - 1 := rfl
      linarith [hy, hdy]
    · dsimp [nonsymmetricBridgeMaterialToWorld, station, h, g]
      have hdz : dz = p.2.2 - z0 := rfl
      linarith [hz, hdz]

/-- For the witness pose B the wall point `(0,1,0)` of `k4LowerWall` is a
material point of the transported entrance square tube. -/
theorem nonsymmetric_witness_b_wall_point_is_material_point :
    ∃ station h g,
      (0, (1, 0)) = nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1
        nonsymmetricWitnessBD2 nonsymmetricWitnessBK nonsymmetricWitnessBD
        nonsymmetricWitnessBZ0 station h g ∧
      |h| + |g| ≤ 1 / Real.sqrt 2 := by
  apply nonsymmetric_gauge_le_one_is_material_point
  · rw [nonsymmetric_witness_b_transverse_norm]
    norm_num
  · exact (nonsymmetric_witness_b_unit_axis).1
  · exact nonsymmetric_witness_b_wall_point_in_tube

#print axioms nonsymmetric_frame_reconstruction
#print axioms nonsymmetric_gauge_le_one_is_material_point
#print axioms nonsymmetric_witness_b_wall_point_is_material_point

/-- For the witness pose A the wall point `(0,1,0)` of `k4LowerWall` is a
material point of the transported entrance square tube. -/
theorem nonsymmetric_witness_wall_point_is_material_point :
    ∃ station h g,
      (0, (1, 0)) = nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessD1
        nonsymmetricWitnessD2 nonsymmetricWitnessK nonsymmetricWitnessD
        nonsymmetricWitnessZ0 station h g ∧
      |h| + |g| ≤ 1 / Real.sqrt 2 := by
  apply nonsymmetric_gauge_le_one_is_material_point
  · rw [nonsymmetric_witness_transverse_norm]
    norm_num
  · exact (nonsymmetric_witness_unit_axis).1
  · exact nonsymmetric_witness_wall_point_in_tube

#print axioms nonsymmetric_witness_wall_point_is_material_point

/-- The material diamond condition `|h| + |g| ≤ 1/sqrt 2` gives the unit
square condition in the coordinates `u = (h+g)/sqrt 2`, `v = (g-h)/sqrt 2`,
which are the entrance-square coordinates used in `BridgeConnected.lean`. -/
theorem nonsymmetric_material_square_coordinates (h g : ℝ)
    (hdiamond : |h| + |g| ≤ 1 / Real.sqrt 2) :
    |(h + g) / Real.sqrt 2| ≤ 1/2 ∧ |(g - h) / Real.sqrt 2| ≤ 1/2 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hhalf : (1 / Real.sqrt 2) / Real.sqrt 2 = 1/2 := by
    rw [div_div, Real.mul_self_sqrt (by norm_num)]
  constructor
  · calc
      |(h + g) / Real.sqrt 2| = |h + g| / Real.sqrt 2 := by
        rw [abs_div, abs_of_pos hsqrt]
      _ ≤ (|h| + |g|) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right (abs_add_le h g) hsqrt.le
      _ ≤ (1 / Real.sqrt 2) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right hdiamond hsqrt.le
      _ = 1/2 := hhalf
  · calc
      |(g - h) / Real.sqrt 2| = |g - h| / Real.sqrt 2 := by
        rw [abs_div, abs_of_pos hsqrt]
      _ ≤ (|g| + |h|) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right (abs_sub g h) hsqrt.le
      _ = (|h| + |g|) / Real.sqrt 2 := by ring
      _ ≤ (1 / Real.sqrt 2) / Real.sqrt 2 :=
        div_le_div_of_nonneg_right hdiamond hsqrt.le
      _ = 1/2 := hhalf

/-- In the entrance-square coordinates the wall point of the witness pose B lies
in the material unit square of the transported tube. -/
theorem nonsymmetric_witness_b_wall_point_in_material_square :
    ∃ station h g,
      (0, (1, 0)) = nonsymmetricBridgeMaterialToWorld nonsymmetricWitnessBD1
        nonsymmetricWitnessBD2 nonsymmetricWitnessBK nonsymmetricWitnessBD
        nonsymmetricWitnessBZ0 station h g ∧
      |(h + g) / Real.sqrt 2| ≤ 1/2 ∧ |(g - h) / Real.sqrt 2| ≤ 1/2 := by
  obtain ⟨station, h, g, hmap, hdiamond⟩ :=
    nonsymmetric_witness_b_wall_point_is_material_point
  refine ⟨station, h, g, hmap, ?_⟩
  exact nonsymmetric_material_square_coordinates h g hdiamond

#print axioms nonsymmetric_material_square_coordinates
#print axioms nonsymmetric_witness_b_wall_point_in_material_square

/- The general nonsymmetric lower-wall gauge inequality. For a point
   `P = (0, 1-u, z0+W)` of the plane `x = 0` with `baseX = -X`, the two
   absolute-value arguments of the gauge are `(sqrt 2 / s) * A` and
   `-(sqrt 2 / s) * B`, where `A = d2*X - d1*W` and
   `B = k*d1*X + s^2*u + k*d2*W`. The identity
   `k*d2*A + d1*B = s^2*(k*X + d1*u)` and the triangle inequality give the
   displayed bound.

   A connected-body exclusion for the nonsymmetric family is NOT asserted here.
   It would additionally require: (1) the formal substitution of the body's
   material-square hypothesis into the gauge; (2) the marker constraints placing
   the three marked support points in the strict wings and in the core;
   (3) the topological step
   `compact_connected_body_has_k4_ordered_core_contacts` instantiated at the
   nonsymmetric pose; (4) the compatibility of the pose with the hypotheses of a
   relaxed passage (entrance tube as the material square, the height-gap-four
   normalization, the roll convention).
   Two further applicability limits: the `baseX` normalization covers only the
   azimuths with `tan φ ≥ s/√2`, since the upper marker has
   `x_up = 1 + d1 - sqrt 2 * d2 / s` and must satisfy `x_up ≤ 1`; and the
   angular condition does not follow from the AXIAL_DEFORMATION contact chain,
   whose endpoints are arbitrary. -/
theorem nonsymmetric_lower_wall_gauge_inequality
    (d1 d2 k D z0 s X u W : ℝ)
    (hs_eq : s = Real.sqrt (d1^2+d2^2)) (hs : 0 < s) (hs2 : s^2 = d1^2+d2^2)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hk : 0 ≤ k) (hX : 0 ≤ X) (hu : 0 ≤ u)
    (hbase : nonsymmetricBridgeBaseX d1 d2 D = -X) :
    Real.sqrt 2 * s * (k*X + d1*u) ≤
      max (k*d2) d1 *
        nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) := by
  let A : ℝ := d2*X - d1*W
  let B : ℝ := k*d1*X + s^2*u + k*d2*W
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hGauge : nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W))
      = (Real.sqrt 2 / s) * (|A| + |B|) := by
    unfold nonsymmetricBridgeTubeGauge
    show |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
          * (d2*(0 - nonsymmetricBridgeBaseX d1 d2 D) - d1*((z0+W) - z0))|
        + |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2))
          * (-k*d1*(0 - nonsymmetricBridgeBaseX d1 d2 D)
            + (Real.sqrt (d1^2+d2^2))^2*((1-u) - 1) - k*d2*((z0+W) - z0))|
        = (Real.sqrt 2 / s) * (|A| + |B|)
    rw [← hs_eq, hbase]
    have harg1 : d2*(0 - -X) - d1*((z0+W) - z0) = A := by dsimp [A]; ring
    have harg2 : -k*d1*(0 - -X) + s^2*((1-u) - 1) - k*d2*((z0+W) - z0) = -B := by
      dsimp [B]; ring
    rw [harg1, harg2]
    simp only [abs_mul, abs_of_pos (div_pos hsqrt2 hs), abs_neg]
    ring
  have hid : k*d2*A + d1*B = s^2*(k*X + d1*u) := by
    dsimp [A, B]
    calc k*d2*(d2*X - d1*W) + d1*(k*d1*X + s^2*u + k*d2*W)
        = k*X*(d1^2 + d2^2) + d1*s^2*u := by ring
      _ = s^2*(k*X + d1*u) := by rw [hs2]; ring
  have htri : |k*d2*A + d1*B| ≤ max (k*d2) d1 * (|A| + |B|) := by
    calc |k*d2*A + d1*B| ≤ |k*d2*A| + |d1*B| := abs_add_le _ _
      _ = k*d2*|A| + d1*|B| := by
          have ha : |k*d2*A| = k*d2*|A| := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hk hd2)]
          have hb : |d1*B| = d1*|B| := by
            rw [abs_mul, abs_of_nonneg hd1]
          rw [ha, hb]
      _ ≤ max (k*d2) d1 * |A| + max (k*d2) d1 * |B| := by
          have h1 : k*d2*|A| ≤ max (k*d2) d1 * |A| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg A)
          have h2 : d1*|B| ≤ max (k*d2) d1 * |B| :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg B)
          linarith
      _ = max (k*d2) d1 * (|A| + |B|) := by ring
  have hpos : 0 ≤ k*X + d1*u := add_nonneg (mul_nonneg hk hX) (mul_nonneg hd1 hu)
  have hnonneg : 0 ≤ s^2*(k*X + d1*u) := mul_nonneg (sq_nonneg s) hpos
  have habs : |k*d2*A + d1*B| = s^2*(k*X + d1*u) := by
    rw [hid, abs_of_nonneg hnonneg]
  have hbound : s^2*(k*X + d1*u) ≤ max (k*d2) d1 * (|A| + |B|) := by
    rw [← habs]
    exact htri
  have hstep : (Real.sqrt 2 / s) * (s^2*(k*X + d1*u))
      ≤ (Real.sqrt 2 / s) * (max (k*d2) d1 * (|A| + |B|)) :=
    mul_le_mul_of_nonneg_left hbound (div_nonneg hsqrt2.le hs.le)
  have hlhs : (Real.sqrt 2 / s) * (s^2*(k*X + d1*u))
      = Real.sqrt 2 * s * (k*X + d1*u) := by
    field_simp [hs.ne']
  have hrhs : (Real.sqrt 2 / s) * (max (k*d2) d1 * (|A| + |B|))
      = max (k*d2) d1 *
          nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) := by
    rw [hGauge]
    ring
  linarith [hstep, hlhs, hrhs]

/-- The strict lower-wall threshold, with no extra factor `k`: if `k > 0` and
`X > max d2 (d1/k) / (sqrt 2 * s)`, then the gauge of every point
`(0, 1-u, z0+W)` with `u ≥ 0` exceeds one. -/
theorem nonsymmetric_lower_wall_gauge_exceeds_one
    (d1 d2 k D z0 s X u W : ℝ)
    (hs_eq : s = Real.sqrt (d1^2+d2^2)) (hs : 0 < s) (hs2 : s^2 = d1^2+d2^2)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hk : 0 < k) (hu : 0 ≤ u)
    (hbase : nonsymmetricBridgeBaseX d1 d2 D = -X)
    (hX : max d2 (d1/k) / (Real.sqrt 2 * s) < X) :
    1 < nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hthr0 : 0 ≤ max d2 (d1/k) / (Real.sqrt 2 * s) :=
    div_nonneg (le_max_of_le_left hd2) (mul_nonneg hsqrt2.le hs.le)
  have hX0 : 0 ≤ X := le_of_lt (lt_of_le_of_lt hthr0 hX)
  have hineq := nonsymmetric_lower_wall_gauge_inequality d1 d2 k D z0 s X u W
    hs_eq hs hs2 hd1 hd2 hk.le hX0 hu hbase
  have hkX : Real.sqrt 2 * s * (k*X) ≤ Real.sqrt 2 * s * (k*X + d1*u) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hd1 hu])
      (mul_nonneg hsqrt2.le hs.le)
  have hineq' : Real.sqrt 2 * s * (k*X) ≤
      max (k*d2) d1 *
        nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) :=
    le_trans hkX hineq
  have hX' : max (k*d2) d1 / (Real.sqrt 2 * s * k) < X := by
    rwa [nonsymmetric_threshold_equivalence d1 d2 k s hk]
  have hmul : max (k*d2) d1 < Real.sqrt 2 * s * (k*X) := by
    have h1 := (div_lt_iff₀ (mul_pos (mul_pos hsqrt2 hs) hk)).mp hX'
    have h2 : X * (Real.sqrt 2 * s * k) = Real.sqrt 2 * s * (k*X) := by ring
    linarith [h1, h2]
  have hlt : max (k*d2) d1 <
      max (k*d2) d1 *
        nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) :=
    lt_of_lt_of_le hmul hineq'
  have hpos : 0 < max (k*d2) d1 := by
    by_contra h
    have hzero : max (k*d2) d1 = 0 :=
      le_antisymm (le_of_not_gt h)
        (le_trans (mul_nonneg hk.le hd2) (le_max_left _ _))
    exact absurd hlt (by rw [hzero]; simp)
  by_contra hle
  have h2 : max (k*d2) d1 *
      nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W)) ≤ max (k*d2) d1 := by
    calc max (k*d2) d1 *
          nonsymmetricBridgeTubeGauge d1 d2 k D z0 (0, (1-u, z0+W))
        ≤ max (k*d2) d1 * 1 :=
          mul_le_mul_of_nonneg_left (le_of_not_gt hle) hpos.le
      _ = max (k*d2) d1 := mul_one _
  linarith [hlt, h2]

#print axioms nonsymmetric_lower_wall_gauge_inequality
#print axioms nonsymmetric_lower_wall_gauge_exceeds_one

/-- The pose-level conditions available from the contact-chain analysis
   (unit axis, inclination bound `7/9 ≤ k`, height gap four `k*D = 4`) do not
   imply the corner-proximity bound required by
   `nonsymmetric_lower_wall_gauge_exceeds_one`. For the displayed rational pose
   the corner-normalized offset
   `X₀ = d1*(D-1) + d2/(sqrt 2 * s) - 1` lies below the threshold
   `T = max d2 (d1/k) / (sqrt 2 * s)` by exactly `1787/9843`, so the hinge
   filter cannot be applied from those conditions alone. -/
theorem nonsymmetric_chain_conditions_do_not_imply_corner_proximity :
    ∃ d1 d2 k D : ℝ,
      0 ≤ d1 ∧ 0 ≤ d2 ∧ 7/9 ≤ k ∧ k^2 + d1^2 + d2^2 = 1 ∧ k*D = 4 ∧
      d1*(D-1) + d2/(Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) - 1
        - max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) = -1787/9843 := by
  refine ⟨760/3281, 1344/3281, 15/17, 68/15, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hs : Real.sqrt ((760/3281 : ℝ)^2 + (1344/3281)^2) = 8/17 := by
      have h : (760/3281 : ℝ)^2 + (1344/3281)^2 = (8/17)^2 := by norm_num
      rw [h]
      exact Real.sqrt_sq (by norm_num)
    have hmax : max (1344/3281 : ℝ) ((760/3281)/(15/17)) = 1344/3281 := by
      norm_num
    have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    rw [hs, hmax]
    field_simp [hsqrt2]
    ring

#print axioms nonsymmetric_chain_conditions_do_not_imply_corner_proximity

/- Forward gauge identity and the conditional corner-marker pose filter.

   IMPORTANT SCOPE: the assembler below is only a corner-marker pose filter. It
   assumes that the two material corners at stations `0` and `D` with
   `h = -1/sqrt 2` lie in the strict wings. The actual axial contact chain of
   AXIAL_DEFORMATION.md / STRESS.md has arbitrary material endpoints and does
   not yet imply those corner markers, as recorded in
   `nonsymmetric_chain_conditions_do_not_imply_corner_proximity`. No global
   exclusion of chains or of the relaxation gap is asserted here. -/

/-- Forward gauge identity: for a material point of the nonsymmetric family the
world gauge is exactly `sqrt 2 * (|h| + |g|)`. -/
theorem nonsymmetric_bridge_tube_gauge_identity
    (d1 d2 k D z0 s station h g : ℝ)
    (hs_eq : s = Real.sqrt (d1^2+d2^2)) (hs : 0 < s) (hs2 : s^2 = d1^2+d2^2)
    (hunit : k^2 + d1^2 + d2^2 = 1) :
    nonsymmetricBridgeTubeGauge d1 d2 k D z0
      (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g)
      = Real.sqrt 2 * (|h| + |g|) := by
  have hk2 : k^2 = 1 - d1^2 - d2^2 := by linarith [hunit]
  have hs3 : s^3 = s*(d1^2+d2^2) := by
    rw [show s^3 = s^2*s by ring, hs2]
    ring
  have hs4 : s^4 = (d1^2+d2^2)^2 := by rw [show s^4 = (s^2)^2 by ring, hs2]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hA : (Real.sqrt 2 / Real.sqrt (d1^2+d2^2)) *
      (d2*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1
            - nonsymmetricBridgeBaseX d1 d2 D)
        - d1*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.2 - z0))
      = Real.sqrt 2 * h := by
    dsimp [nonsymmetricBridgeMaterialToWorld]
    rw [← hs_eq]
    field_simp [hs.ne']
    ring_nf
    simp only [hs2]
    ring
  have hB : (Real.sqrt 2 / Real.sqrt (d1^2+d2^2)) *
      (-k*d1*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1
              - nonsymmetricBridgeBaseX d1 d2 D)
        + (Real.sqrt (d1^2+d2^2))^2
            *((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.1 - 1)
        - k*d2*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.2 - z0))
      = Real.sqrt 2 * g := by
    dsimp [nonsymmetricBridgeMaterialToWorld]
    rw [← hs_eq]
    field_simp [hs.ne']
    ring_nf
    simp only [hs2, hs3, hs4, hk2]
    ring
  unfold nonsymmetricBridgeTubeGauge
  show |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2)) *
        (d2*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1
              - nonsymmetricBridgeBaseX d1 d2 D)
          - d1*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.2 - z0))|
      + |(Real.sqrt 2 / Real.sqrt (d1^2+d2^2)) *
        (-k*d1*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1
                - nonsymmetricBridgeBaseX d1 d2 D)
          + (Real.sqrt (d1^2+d2^2))^2
              *((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.1 - 1)
          - k*d2*((nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.2 - z0))|
      = Real.sqrt 2 * (|h| + |g|)
  rw [hA, hB]
  simp only [abs_mul, abs_of_pos hsqrt2]
  ring

/-- A material point of the entrance square has world gauge at most one. -/
theorem nonsymmetric_bridge_material_square_in_tube
    (d1 d2 k D z0 s station h g : ℝ)
    (hs_eq : s = Real.sqrt (d1^2+d2^2)) (hs : 0 < s) (hs2 : s^2 = d1^2+d2^2)
    (hunit : k^2 + d1^2 + d2^2 = 1)
    (hsquare : |h| + |g| ≤ 1 / Real.sqrt 2) :
    nonsymmetricBridgeTubeGauge d1 d2 k D z0
      (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g) ≤ 1 := by
  rw [nonsymmetric_bridge_tube_gauge_identity d1 d2 k D z0 s station h g hs_eq hs hs2 hunit]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc Real.sqrt 2 * (|h| + |g|) ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hsquare hsqrt2.le
    _ = 1 := by field_simp [hsqrt2.ne']

/-- Conditional corner-marker pose filter: for a compact connected body inside
`K4` that lies in the transported entrance square tube and contains the two
corner markers in the strict wings, the corrected strict margin
`X > max d2 (d1/k) / (sqrt 2 * s)` is impossible. This is not a statement
about passing bodies or about the axial contact chain. -/
theorem nonsymmetric_corner_pose_no_connected_tube_body
    {body : Set OrourkeSofa.K4Point}
    (d1 d2 k D z0 : ℝ)
    (hs : 0 < Real.sqrt (d1^2+d2^2))
    (hunit : k^2 + d1^2 + d2^2 = 1)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hk : 0 < k)
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ OrourkeSofa.k4CorridorRegion)
    (hmaterialSquare : ∀ p, p ∈ body → ∃ station h g,
      p = nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g ∧
        |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerBody : nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 0 (-1/Real.sqrt 2) 0 ∈ body)
    (hupperBody : nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 D (-1/Real.sqrt 2) 0 ∈ body)
    (hlowerWing : nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 0 (-1/Real.sqrt 2) 0 ∈
      OrourkeSofa.k4LowerStrictWing)
    (hupperWing : nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 D (-1/Real.sqrt 2) 0 ∈
      OrourkeSofa.k4UpperStrictWing)
    (hmargin : max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) <
      -(nonsymmetricBridgeBaseX d1 d2 D)) :
    False := by
  have hlowerNonempty : (body ∩ OrourkeSofa.k4LowerStrictWing).Nonempty :=
    ⟨_, hlowerBody, hlowerWing⟩
  have hupperNonempty : (body ∩ OrourkeSofa.k4UpperStrictWing).Nonempty :=
    ⟨_, hupperBody, hupperWing⟩
  obtain ⟨a, _, haBody, _, haWall, _, _⟩ :=
    compact_connected_body_has_k4_ordered_core_contacts
      hbodyCompact hbodyConnected hcorridor hlowerNonempty hupperNonempty
  have ha : a.1 = 0 ∧ 0 ≤ a.2.1 ∧ a.2.1 ≤ 1 ∧ 0 ≤ a.2.2 ∧ a.2.2 ≤ 1 := by
    have hw := haWall
    simp [OrourkeSofa.k4LowerWall] at hw
    rcases hw with ⟨hx, hlo, hhi⟩
    exact ⟨hx, (Prod.mk_le_mk.mp hlo).1, (Prod.mk_le_mk.mp hhi).1,
      (Prod.mk_le_mk.mp hlo).2, (Prod.mk_le_mk.mp hhi).2⟩
  obtain ⟨station, h, g, hmap, hsquare⟩ := hmaterialSquare a haBody
  have hle : nonsymmetricBridgeTubeGauge d1 d2 k D z0 a ≤ 1 := by
    rw [hmap]
    exact nonsymmetric_bridge_material_square_in_tube d1 d2 k D z0
      (Real.sqrt (d1^2+d2^2)) station h g rfl hs (Real.sq_sqrt (by positivity))
      hunit hsquare
  let u : ℝ := 1 - a.2.1
  let W : ℝ := a.2.2 - z0
  have hu : 0 ≤ u := by dsimp [u]; linarith [ha.2.2.2]
  have hpoint : a = (0, (1 - u, z0 + W)) := by
    apply Prod.ext
    · exact ha.1
    · apply Prod.ext
      · dsimp [u]; ring
      · dsimp [W]; ring
  have hgt : 1 < nonsymmetricBridgeTubeGauge d1 d2 k D z0 a := by
    rw [hpoint]
    exact nonsymmetric_lower_wall_gauge_exceeds_one d1 d2 k D z0
      (Real.sqrt (d1^2+d2^2)) (-(nonsymmetricBridgeBaseX d1 d2 D)) u W
      rfl hs (Real.sq_sqrt (by positivity)) hd1 hd2 hk hu (by ring) hmargin
  linarith [hle, hgt]

#print axioms nonsymmetric_bridge_tube_gauge_identity
#print axioms nonsymmetric_bridge_material_square_in_tube
#print axioms nonsymmetric_corner_pose_no_connected_tube_body

/- The bridge from the axial contact chain to the corner-marker hinge filter.

   The documented chain constraints of AXIAL_DEFORMATION.md (the support table
   rows, the cost budget, the bounds on D, the corner-normal obstruction at the
   world corner points) constrain the stations and the transverse differences of
   the chain's vertices. They do not constrain the base abscissa of the bridge
   pose. The exact missing condition is a corner-proximity bound: the body must
   contain a material point `(σ,h,g)` with
   `d1*σ + (d2/s)*h - (k*d1/s)*g > 1 + max d2 (d1/k) / (sqrt 2 * s)`.
   The first lemma is the bridge step: such a point, together with the corridor
   bound `x ≤ 1`, forces the base offset above the L2 threshold. The second
   lemma is an exact witness at the level of the chain inequalities: the
   documented five-point chain instance passes the support table and the cost
   budget, while at the displayed azimuth the corner-proximity quantity falls
   below the threshold. Neither lemma is a body, a passage or a global exclusion
   of chains or of the relaxation gap. -/

/-- Bridge step: a strict corner-proximity point plus the corridor bound
`x ≤ 1` forces the base offset above the L2 threshold. The strictness is
essential, since `nonsymmetric_lower_wall_gauge_exceeds_one` needs
`max d2 (d1/k) / (sqrt 2 * s) < X`. -/
theorem nonsymmetric_corner_proximity_forces_margin
    (d1 d2 k s σ h g xb : ℝ)
    (hx : xb + d1*σ + (d2/s)*h - (k*d1/s)*g ≤ 1)
    (hprox : 1 + max d2 (d1/k) / (Real.sqrt 2 * s) <
      d1*σ + (d2/s)*h - (k*d1/s)*g) :
    max d2 (d1/k) / (Real.sqrt 2 * s) < -xb := by
  linarith

/-- Exact witness at the level of the chain inequalities. The documented
five-point chain instance `D = 32/7` with gaps `1, 9/7, 9/7, 1`, transverse
amounts `0, 8/7, 8/7, 0` and support choices lower, lower, upper, upper passes
the support table rows and the cost budget, while at the azimuth
`d1 = sqrt 15 / 16`, `d2 = 3*sqrt 5 / 16`, `k = 7/8` the corner-proximity
quantity is at most `d2 / (sqrt 2 * s)`, which is at most the L2 threshold
`max d2 (d1/k) / (sqrt 2 * s)`. -/
theorem nonsymmetric_chain_instance_corner_proximity_failure :
    (1 ≤ (0 : ℝ) + 8/7) ∧
      (32/7 ≤ 9/7 + 9/7 + 8/7 + 8/7) ∧
      (1 ≤ 8/7 + (0 : ℝ)) ∧
      (1 + 9/7 + 9/7 + 1 ≤ 160/33) ∧
      ((Real.sqrt 15/16)*(32/7 - 1)
          + (3*Real.sqrt 5/16)/(Real.sqrt 2 * (Real.sqrt 15/8)) - 1
        ≤ (3*Real.sqrt 5/16)/(Real.sqrt 2 * (Real.sqrt 15/8))) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsq : Real.sqrt 15 < 112/25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have h1 : (Real.sqrt 15/16)*(32/7 - 1) ≤ 1 := by linarith
  linarith

#print axioms nonsymmetric_corner_proximity_forces_margin
#print axioms nonsymmetric_chain_instance_corner_proximity_failure

/- Audit of the documented four-edge support pattern at the witness pose B.

   The pattern of AXIAL_DEFORMATION.md has stations `0, 1, D/2, D-1, D` and
   transverse positions `A, B, B, B, A` with `A = (-1/2,1/2)` and
   `B = (1/2,-1/2)` in the entrance square coordinates, that is the material
   corners `(h,g) = (-1/sqrt 2,0)` and `(1/sqrt 2,0)`. At `D = 68/15` the
   gaps become `1, 19/15, 19/15, 1`, the transverse amounts become
   `0, 4*sqrt 17/15, 4*sqrt 17/15, 0` and the slopes
   `w2 = (-2*sqrt 17/15, 2*sqrt 17/15)`, `w3 = (2*sqrt 17/15, -2*sqrt 17/15)`.
   The first lemma records that the support table rows, the cost budget and the
   signed transverse constraint all hold for this reparametrization; they reduce
   to `sqrt 17 ≥ 15/4`. The second lemma records the first exact equation that
   breaks: the two corner-`B` points at stations `1` and `D-1` have heights
   `1 + k` and `1 + k*(D-1)`, both in `(1,5)`, hence both lie in the core and
   need `z ∈ [0,1]`, while their `z`-separation is
   `d2*(D-2) = 51072/49215 > 1`. Both are point/support configuration
   statements, not a body and not a passage. -/

/-- The reparametrized four-edge support pattern at `D = 68/15` passes the
support table rows, the cost budget and the signed transverse constraint. -/
theorem nonsymmetric_pattern_reparametrized_passes_support_rows :
    (1 ≤ (0 : ℝ) + 4*Real.sqrt 17/15) ∧
      (68/15 ≤ 19/15 + 19/15 + 4*Real.sqrt 17/15 + 4*Real.sqrt 17/15) ∧
      (1 ≤ 4*Real.sqrt 17/15 + (0 : ℝ)) ∧
      (1 + 19/15 + 19/15 + 1 ≤ 160/33) := by
  have h : (15/4 : ℝ) < Real.sqrt 17 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> linarith

/-- The reparametrized pattern is incompatible with the witness pose B: the two
corner-`B` points cannot both lie in the unit `z`-slab of the core. -/
theorem nonsymmetric_witness_b_pattern_z_slab_obstruction (z0 : ℝ) :
    ¬ (0 ≤ z0 + (1344/3281 : ℝ) - (760/3281)/(Real.sqrt 2 * (8/17)) ∧
       z0 + (1344/3281 : ℝ)*(68/15 - 1)
          - (760/3281)/(Real.sqrt 2 * (8/17)) ≤ 1) := by
  intro h
  have hgt : (1344/3281 : ℝ)*(68/15 - 2) > 1 := by norm_num
  linarith [h.1, h.2, hgt]

#print axioms nonsymmetric_pattern_reparametrized_passes_support_rows
#print axioms nonsymmetric_witness_b_pattern_z_slab_obstruction

/- The same audit for the abstract chain witness C of
   `nonsymmetric_chain_instance_corner_proximity_failure`: `k = 7/8`,
   `d1 = sqrt 15 / 16`, `d2 = 3*sqrt 5 / 16`, `D = 32/7`, with the documented
   five-point pattern at stations `0, 1, 16/7, D-1, D` and transverse positions
   `A, B, B, B, A`. The mapping convention is `h = (u-v)/sqrt 2`,
   `g = (u+v)/sqrt 2`, so `B = (1/2,-1/2)` is the material corner
   `(h,g) = (1/sqrt 2, 0)`. The two corner-`B` points at stations `1` and
   `D-1` have heights in `(1,5)`, hence lie in the core whenever they lie in
   `K4`, so both need `z ∈ [0,1]`. Their `z`-separation is
   `d2*(D-2) = 27*sqrt 5/56 > 1`, independently of `z0`. This is a geometric
   compatibility check of this witness only, not a general chain exclusion. -/

/-- The two corner-`B` points of the pattern at witness C have heights in
`(1,5)`, so `k4_corridor_middle_height_is_core` puts them in the core. -/
theorem nonsymmetric_chain_witness_c_corner_b_heights :
    (1 < 1 + (7/8 : ℝ)*1 ∧ 1 + (7/8 : ℝ)*1 < 5) ∧
      (1 < 1 + (7/8 : ℝ)*(32/7 - 1) ∧ 1 + (7/8 : ℝ)*(32/7 - 1) < 5) := by
  norm_num

/-- The five-point pattern at witness C cannot be placed in `K4` for any `z0`:
the two corner-`B` points cannot both satisfy the core condition `z ∈ [0,1]`,
because their `z`-separation is `d2*(D-2) = 27*sqrt 5/56 > 1`. -/
theorem nonsymmetric_chain_witness_c_pattern_z_slab_obstruction (z0 : ℝ) :
    ¬ (0 ≤ z0 + (3*Real.sqrt 5/16 : ℝ)
          - (Real.sqrt 15/16)/(Real.sqrt 2 * (Real.sqrt 15/8)) ∧
       z0 + (3*Real.sqrt 5/16 : ℝ)*(32/7 - 1)
          - (Real.sqrt 15/16)/(Real.sqrt 2 * (Real.sqrt 15/8)) ≤ 1) := by
  intro h
  have hsq : (56/27 : ℝ) < Real.sqrt 5 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hgt : (3*Real.sqrt 5/16 : ℝ)*(32/7 - 2) > 1 := by linarith
  linarith [h.1, h.2, hgt]

#print axioms nonsymmetric_chain_witness_c_corner_b_heights
#print axioms nonsymmetric_chain_witness_c_pattern_z_slab_obstruction

/-- Local copy of the height-one-to-five core lemma of
`BridgeConnected.lean`: a point of `k4CorridorRegion` with `1 < y < 5` lies in
`k4CoreRegion`. It is restated here because `BridgeConnected` imports this
file, so it cannot be imported back. -/
theorem nonsymmetric_corridor_middle_height_is_core (point : OrourkeSofa.K4Point)
    (hcorridor : point ∈ OrourkeSofa.k4CorridorRegion)
    (hylo : 1 < point.2.1) (hyhi : point.2.1 < 5) :
    point ∈ OrourkeSofa.k4CoreRegion := by
  change (point ∈ OrourkeSofa.k4LowerClosure ∪ OrourkeSofa.k4CoreRegion) ∨
    point ∈ OrourkeSofa.k4UpperClosure at hcorridor
  rcases hcorridor with hLC | hUpper
  · rcases hLC with hLower | hCore
    · have hLowerY : point.2.1 ≤ 1 := by
        change point.1 ∈ Set.Iic (0 : ℝ) ∧
          point.2 ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) at hLower
        have hy : point.2.1 ∈ Set.Icc (0 : ℝ) 1 := (Set.mem_prod.mp hLower.2).1
        exact (Set.mem_Icc.mp hy).2
      linarith
    · exact hCore
  · have hUpperY : 5 ≤ point.2.1 := by
      change point.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        point.2 ∈ (Set.Icc (5 : ℝ) 6 ×ˢ Set.Ici (1 : ℝ)) at hUpper
      have hy : point.2.1 ∈ Set.Icc (5 : ℝ) 6 := (Set.mem_prod.mp hUpper.2).1
      exact (Set.mem_Icc.mp hy).1
    linarith

/-- Direct composition of the two verified C-lemmas: for every `z0` the corner-`B`
points at stations `1` and `D-1` of the five-point pattern at witness C cannot
both lie in `k4CorridorRegion`. This is a no-placement statement for these two
points only, not a body, not a chain and not a passage. -/
theorem nonsymmetric_chain_witness_c_pattern_not_in_k4 (z0 : ℝ) :
    ¬ (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
          (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CorridorRegion ∧
       nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
          (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0 ∈
          OrourkeSofa.k4CorridorRegion) := by
  intro ⟨h1, h3⟩
  have hh := nonsymmetric_chain_witness_c_corner_b_heights
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h15 : Real.sqrt 15/8 ≠ 0 := by positivity
  have hs2 : (Real.sqrt 15/16 : ℝ)^2 + (3*Real.sqrt 5/16)^2 = (Real.sqrt 15/8)^2 := by
    have ha : (Real.sqrt 15/16 : ℝ)^2 = 15/256 := by
      calc (Real.sqrt 15/16 : ℝ)^2 = (Real.sqrt 15)^2/16^2 := div_pow _ _ _
        _ = 15/256 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hb : (3*Real.sqrt 5/16 : ℝ)^2 = 45/256 := by
      calc (3*Real.sqrt 5/16 : ℝ)^2 = (3*Real.sqrt 5)^2/16^2 := div_pow _ _ _
        _ = 3^2*(Real.sqrt 5)^2/16^2 := by rw [mul_pow]
        _ = 45/256 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hc : (Real.sqrt 15/8 : ℝ)^2 = 15/64 := by
      calc (Real.sqrt 15/8 : ℝ)^2 = (Real.sqrt 15)^2/8^2 := div_pow _ _ _
        _ = 15/64 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [ha, hb, hc]
    norm_num
  have hs : Real.sqrt ((Real.sqrt 15/16 : ℝ)^2 + (3*Real.sqrt 5/16)^2)
      = Real.sqrt 15/8 := by
    rw [hs2]
    exact Real.sqrt_sq (by positivity)
  have hy1 : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0).2.1 = 1 + (7/8 : ℝ)*1 := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  have hy3 : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0).2.1 = 1 + (7/8 : ℝ)*(32/7 - 1) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  have hc1 : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0) ∈ OrourkeSofa.k4CoreRegion := by
    apply nonsymmetric_corridor_middle_height_is_core _ h1
    · rw [hy1]; exact hh.1.1
    · rw [hy1]; exact hh.1.2
  have hc3 : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0) ∈ OrourkeSofa.k4CoreRegion := by
    apply nonsymmetric_corridor_middle_height_is_core _ h3
    · rw [hy3]; exact hh.2.1
    · rw [hy3]; exact hh.2.2
  have hz1 : 0 ≤ (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0).2.2 := by
    have hc := hc1
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc] at hc
    rcases hc with ⟨_, ⟨_, ⟨hz0, _⟩⟩⟩
    exact hz0
  have hz3 : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0).2.2 ≤ 1 := by
    have hc := hc3
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc] at hc
    rcases hc with ⟨_, ⟨_, ⟨_, hz1'⟩⟩⟩
    exact hz1'
  have hz1eq : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0).2.2
      = z0 + (3*Real.sqrt 5/16) - (Real.sqrt 15/16)/(Real.sqrt 2 * (Real.sqrt 15/8)) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    rw [hs]
    field_simp [hsqrt2.ne', h15]
    ring
  have hz3eq : (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
      (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0).2.2
      = z0 + (3*Real.sqrt 5/16)*(32/7 - 1)
          - (Real.sqrt 15/16)/(Real.sqrt 2 * (Real.sqrt 15/8)) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    rw [hs]
    field_simp [hsqrt2.ne', h15]
    ring
  have hob := nonsymmetric_chain_witness_c_pattern_z_slab_obstruction z0
  apply hob
  refine ⟨?_, ?_⟩
  · rw [← hz1eq]; exact hz1
  · rw [← hz3eq]; exact hz3

#print axioms nonsymmetric_corridor_middle_height_is_core
#print axioms nonsymmetric_chain_witness_c_pattern_not_in_k4

/- The five-point corner pattern at `k = 7/8`, `D = 32/7`: a strict finite
   dichotomy. The two corner-`B` points at stations `1` and `D-1` have
   `z`-separation `d2*(D-2) = d2*18/7`, so a separation above one rules out a
   simultaneous placement of both points in the corridor. Otherwise `d2 ≤ 7/18`,
   and the remaining azimuth interval is covered by the margin estimate below,
   which puts the base offset above the L2 threshold
   `T = max d2 (d1/k) / (sqrt 2 * s)`. This is a statement about this
   five-point pattern and its corner markers only: it is not a statement about
   an arbitrary actual contact chain, a passing body or a global bound. -/

/-- Exact value of the quadratic `Q(t) = -t^2 + 2 c t + c^2 - 2` with
`c = (25 sqrt 30 - 64)/56` at the left endpoint `t = sqrt 30 / 16` of the
remaining azimuth interval. -/
theorem nonsymmetric_corner_pattern_q_endpoint :
    -(Real.sqrt 30/16)^2 + 2*((25*Real.sqrt 30 - 64)/56)*(Real.sqrt 30/16)
      + ((25*Real.sqrt 30 - 64)/56)^2 - 2
      = (42913 - 7296*Real.sqrt 30)/6272 := by
  have hr2 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [hr2]
  ring

/-- The endpoint value is positive, since
`42913^2 = 1841525569 > 1596948480 = 7296^2 * 30`. -/
theorem nonsymmetric_corner_pattern_q_endpoint_positive :
    0 < (42913 - 7296*Real.sqrt 30)/6272 := by
  have hq : Real.sqrt 30 < 42913/7296 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have h1 := mul_lt_mul_of_pos_left hq (by norm_num : (0:ℝ) < 7296)
  have h2 : 7296 * (42913/7296 : ℝ) = 42913 := by norm_num
  have hpos : 0 < 42913 - 7296*Real.sqrt 30 := by linarith [h1, h2]
  exact div_pos hpos (by norm_num)

/-- On `sqrt 30 / 16 ≤ t < 8/7` the quadratic `Q` is positive, because
`c > 8/7` makes it increasing there and its left endpoint value is positive.
Equivalently `2*(1+t^2) < (t+c)^2`. -/
theorem nonsymmetric_corner_pattern_q_positive (t : ℝ)
    (ht0 : Real.sqrt 30/16 ≤ t) (ht1 : t < 8/7) :
    2*(1 + t^2) < (t + (25*Real.sqrt 30 - 64)/56)^2 := by
  have hc : 8/7 < (25*Real.sqrt 30 - 64)/56 := by
    have h30 : (128/25 : ℝ) < Real.sqrt 30 := by
      apply (Real.lt_sqrt (by norm_num)).2
      norm_num
    linarith [h30]
  have ht0hi : Real.sqrt 30/16 < 8/7 := by
    have h : Real.sqrt 30 < 128/7 := by
      apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
      norm_num
    linarith [h]
  have hQ0 : 0 < -(Real.sqrt 30/16)^2 + 2*((25*Real.sqrt 30 - 64)/56)*(Real.sqrt 30/16)
      + ((25*Real.sqrt 30 - 64)/56)^2 - 2 := by
    rw [nonsymmetric_corner_pattern_q_endpoint]
    exact nonsymmetric_corner_pattern_q_endpoint_positive
  have hdiff : (-(t^2) + 2*((25*Real.sqrt 30 - 64)/56)*t
        + ((25*Real.sqrt 30 - 64)/56)^2 - 2)
      - (-(Real.sqrt 30/16)^2 + 2*((25*Real.sqrt 30 - 64)/56)*(Real.sqrt 30/16)
        + ((25*Real.sqrt 30 - 64)/56)^2 - 2)
      = (t - Real.sqrt 30/16)*(2*((25*Real.sqrt 30 - 64)/56) - t - Real.sqrt 30/16) := by
    ring
  have hfac : 0 ≤ (t - Real.sqrt 30/16)
      * (2*((25*Real.sqrt 30 - 64)/56) - t - Real.sqrt 30/16) :=
    mul_nonneg (by linarith [ht0]) (by linarith [hc, ht1, ht0hi])
  have hQ : 0 < -(t^2) + 2*((25*Real.sqrt 30 - 64)/56)*t
      + ((25*Real.sqrt 30 - 64)/56)^2 - 2 := by linarith [hQ0, hdiff, hfac]
  have hid : (t + (25*Real.sqrt 30 - 64)/56)^2 - 2*(1 + t^2)
      = -(t^2) + 2*((25*Real.sqrt 30 - 64)/56)*t
        + ((25*Real.sqrt 30 - 64)/56)^2 - 2 := by ring
  linarith [hQ, hid]

/-- Branch B of the dichotomy in `d1, d2` form: for `d2 < 8/7 * d1` with
`sqrt 30 / 16 ≤ d2/d1` the margin `d2 + c*d1` exceeds `sqrt 30 / 8`, which is
the division-free form of the threshold comparison. -/
theorem nonsymmetric_corner_pattern_branch_b (d1 d2 : ℝ)
    (hd1 : 0 < d1) (hd2 : 0 ≤ d2)
    (hnorm : d1^2 + d2^2 = 15/64)
    (hupper : Real.sqrt 30/16 ≤ d2/d1)
    (hbranch : d2 < 8/7 * d1) :
    8*d1/7 < (d1*(32/7 - 1) - 1) * (Real.sqrt 30/8) + d2 := by
  have ht1 : d2/d1 < 8/7 := (div_lt_iff₀ hd1).mpr (by linarith [hbranch])
  have hQ := nonsymmetric_corner_pattern_q_positive (d2/d1) hupper ht1
  have hdt : d1 * (d2/d1) = d2 := by field_simp [ne_of_gt hd1]
  have hmul := mul_lt_mul_of_pos_left hQ (sq_pos_of_pos hd1)
  have h1 : d1^2 * (2*(1 + (d2/d1)^2)) = 2*(d1^2 + d2^2) := by
    calc d1^2 * (2*(1 + (d2/d1)^2)) = 2*(d1^2 + (d1*(d2/d1))^2) := by ring
      _ = 2*(d1^2 + d2^2) := by rw [hdt]
  have h2 : d1^2 * ((d2/d1 + (25*Real.sqrt 30 - 64)/56)^2)
      = (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)^2 := by
    calc d1^2 * ((d2/d1 + (25*Real.sqrt 30 - 64)/56)^2)
        = (d1*(d2/d1) + ((25*Real.sqrt 30 - 64)/56)*d1)^2 := by ring
      _ = (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)^2 := by rw [hdt]
  rw [h1, h2, hnorm] at hmul
  have hT2 : 30/64 < (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)^2 := by linarith [hmul]
  have hT2' : 30/64 < (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)
      * (d2 + ((25*Real.sqrt 30 - 64)/56)*d1) := by
    have hsq : (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)^2
        = (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)
          * (d2 + ((25*Real.sqrt 30 - 64)/56)*d1) := by ring
    rw [hsq] at hT2
    exact hT2
  have hcpos : 0 < (25*Real.sqrt 30 - 64)/56 := by
    have h30 : (128/25 : ℝ) < Real.sqrt 30 := by
      apply (Real.lt_sqrt (by norm_num)).2
      norm_num
    linarith [h30]
  have hTpos : 0 < d2 + ((25*Real.sqrt 30 - 64)/56)*d1 := by
    have hcd : 0 < ((25*Real.sqrt 30 - 64)/56)*d1 := mul_pos hcpos hd1
    linarith [hd2, hcd]
  have hsqrt : Real.sqrt (30/64) = Real.sqrt 30/8 := by
    rw [Real.sqrt_div (by norm_num), show (64:ℝ) = 8^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hT : Real.sqrt 30/8 < d2 + ((25*Real.sqrt 30 - 64)/56)*d1 := by
    rw [← hsqrt]
    by_contra hnot
    have hle : d2 + ((25*Real.sqrt 30 - 64)/56)*d1 ≤ Real.sqrt (30/64) :=
      not_lt.mp hnot
    have ha : (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)
          * (d2 + ((25*Real.sqrt 30 - 64)/56)*d1)
        ≤ (d2 + ((25*Real.sqrt 30 - 64)/56)*d1) * Real.sqrt (30/64) :=
      mul_le_mul_of_nonneg_left hle hTpos.le
    have hb : (d2 + ((25*Real.sqrt 30 - 64)/56)*d1) * Real.sqrt (30/64)
        ≤ Real.sqrt (30/64) * Real.sqrt (30/64) :=
      mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    have hsq30 : Real.sqrt (30/64) * Real.sqrt (30/64) = 30/64 :=
      Real.mul_self_sqrt (by norm_num)
    linarith [ha, hb, hsq30, hT2']
  have hid : (d1*(32/7 - 1) - 1) * (Real.sqrt 30/8) + d2 - 8*d1/7
      = (d2 + ((25*Real.sqrt 30 - 64)/56)*d1) - Real.sqrt 30/8 := by ring
  linarith [hT, hid]

/-- The strict azimuth dichotomy for the five-point corner pattern at
`k = 7/8`, `D = 32/7`: with `s = sqrt 15 / 8`, `d1, d2 ≥ 0`,
`d1^2 + d2^2 = 15/64`, the upper-marker condition `d1 ≤ sqrt 2 * d2 / s` and
the `z`-slab bound `d2 * 18/7 ≤ 1`, the base offset lies strictly above the
L2 threshold `max d2 (d1/k) / (sqrt 2 * s)`. -/
theorem nonsymmetric_corner_pattern_azimuth_dichotomy (d1 d2 : ℝ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hnorm : d1^2 + d2^2 = 15/64)
    (hupper : d1 ≤ Real.sqrt 2 * d2 / Real.sqrt (d1^2+d2^2))
    (hslab : d2 * (32/7 - 2) ≤ 1) :
    max d2 (d1 / (7/8)) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2))
      < -(nonsymmetricBridgeBaseX d1 d2 (32/7)) := by
  have hs_eq : Real.sqrt (d1^2+d2^2) = Real.sqrt 15/8 := by
    rw [hnorm]
    have h : (Real.sqrt 15/8 : ℝ)^2 = 15/64 := by
      calc (Real.sqrt 15/8 : ℝ)^2 = (Real.sqrt 15)^2/8^2 := div_pow _ _ _
        _ = 15/64 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h]
    exact Real.sqrt_sq (by positivity)
  have hs_pos : 0 < Real.sqrt (d1^2+d2^2) := by rw [hs_eq]; positivity
  have hd2le : d2 ≤ 7/18 := by linarith [hslab]
  have hd2sq : d2^2 ≤ (7/18 : ℝ)^2 := by
    have h := mul_le_mul hd2le hd2le hd2 (by norm_num : (0:ℝ) ≤ 7/18)
    calc d2^2 = d2*d2 := by ring
      _ ≤ (7/18)*(7/18) := h
      _ = (7/18 : ℝ)^2 := by ring
  have hd1sq : 431/5184 ≤ d1^2 := by
    have h : d1^2 = 15/64 - d2^2 := by linarith [hnorm]
    have h2 : 15/64 - (7/18 : ℝ)^2 = 431/5184 := by norm_num
    linarith [h, hd2sq, h2]
  have hd1gt : 7/25 < d1 := by
    have hsq : (7/25 : ℝ)^2 < d1^2 := by
      have h1 : (431/5184 : ℝ) > (7/25)^2 := by norm_num
      linarith [hd1sq, h1]
    by_contra hnot
    have hle : d1 ≤ 7/25 := le_of_not_gt hnot
    have hpow : d1^2 ≤ (7/25 : ℝ)^2 := by
      calc d1^2 = d1*d1 := by ring
        _ ≤ (7/25)*d1 := mul_le_mul_of_nonneg_right hle hd1
        _ ≤ (7/25)*(7/25) := mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = (7/25 : ℝ)^2 := by ring
    linarith [hsq, hpow]
  have hd1pos : 0 < d1 := by linarith [hd1gt]
  have hsqrt30 : Real.sqrt 2 * Real.sqrt 15 = Real.sqrt 30 := by
    rw [← Real.sqrt_mul (by norm_num), show (2:ℝ)*15 = 30 by norm_num]
  have hup1 : d1 * Real.sqrt (d1^2+d2^2) ≤ Real.sqrt 2 * d2 :=
    (le_div_iff₀ hs_pos).mp hupper
  have hup2 : d1 * Real.sqrt (d1^2+d2^2) * (Real.sqrt 2/2) ≤ d2 := by
    have h := mul_le_mul_of_nonneg_right hup1 (by positivity : 0 ≤ Real.sqrt 2/2)
    have hr : (Real.sqrt 2 * d2) * (Real.sqrt 2/2) = d2 := by
      have : (Real.sqrt 2 * d2) * (Real.sqrt 2/2) = d2 * (Real.sqrt 2 * Real.sqrt 2) / 2 := by
        ring
      rw [this, Real.mul_self_sqrt (by norm_num)]
      ring
    linarith [h, hr]
  have hup3 : d1 * Real.sqrt (d1^2+d2^2) * (Real.sqrt 2/2)
      = (Real.sqrt 30/16) * d1 := by
    calc d1 * Real.sqrt (d1^2+d2^2) * (Real.sqrt 2/2)
        = d1 * (Real.sqrt 15/8) * (Real.sqrt 2/2) := by rw [hs_eq]
      _ = (Real.sqrt 2 * Real.sqrt 15)/16 * d1 := by ring
      _ = (Real.sqrt 30/16) * d1 := by rw [hsqrt30]
  have hupper' : Real.sqrt 30/16 ≤ d2/d1 := by
    apply (le_div_iff₀ hd1pos).mpr
    linarith [hup2, hup3]
  unfold nonsymmetricBridgeBaseX
  rw [hs_eq]
  have hd1k : d1/(7/8) = 8*d1/7 := by ring
  rw [hd1k]
  have hBpos : 0 < Real.sqrt 2 * (Real.sqrt 15/8) := by positivity
  have hBne : Real.sqrt 2 * (Real.sqrt 15/8) ≠ 0 := ne_of_gt hBpos
  have hcancel : (d2/(Real.sqrt 2 * (Real.sqrt 15/8))) * (Real.sqrt 2 * (Real.sqrt 15/8)) = d2 := by
    field_simp [hBne]
  have hrw : (-(1 - d1*(32/7-1) - d2/(Real.sqrt 2 * (Real.sqrt 15/8))))
      * (Real.sqrt 2 * (Real.sqrt 15/8))
      = (d1*(32/7-1) - 1) * (Real.sqrt 2 * (Real.sqrt 15/8)) + d2 := by
    calc (-(1 - d1*(32/7-1) - d2/(Real.sqrt 2 * (Real.sqrt 15/8))))
          * (Real.sqrt 2 * (Real.sqrt 15/8))
        = (d1*(32/7-1) - 1) * (Real.sqrt 2 * (Real.sqrt 15/8))
          + (d2/(Real.sqrt 2 * (Real.sqrt 15/8))) * (Real.sqrt 2 * (Real.sqrt 15/8)) := by ring
      _ = (d1*(32/7-1) - 1) * (Real.sqrt 2 * (Real.sqrt 15/8)) + d2 := by rw [hcancel]
  rw [div_lt_iff₀ hBpos, hrw]
  rcases le_or_gt (8*d1/7) d2 with hA | hB
  · rw [max_eq_left hA]
    have hA1 : 0 < d1*(32/7-1) - 1 := by linarith [hd1gt]
    have hA2 : 0 < (d1*(32/7-1) - 1) * (Real.sqrt 2 * (Real.sqrt 15/8)) :=
      mul_pos hA1 hBpos
    linarith [hA2]
  · rw [max_eq_right (le_of_lt hB)]
    have hbranch := nonsymmetric_corner_pattern_branch_b d1 d2 hd1pos hd2 hnorm hupper'
      (by linarith [hB])
    have hB' : Real.sqrt 2 * (Real.sqrt 15/8) = Real.sqrt 30/8 := by
      have : Real.sqrt 2 * (Real.sqrt 15/8) = (Real.sqrt 2 * Real.sqrt 15)/8 := by ring
      rw [this, hsqrt30]
    rw [hB']
    exact hbranch

/-- First branch of the finite dichotomy: if the `z`-separation
`d2*(32/7 - 2)` of the two corner-`B` points exceeds one, those two points
cannot both lie in `k4CorridorRegion`, for any `z0` and any `d1, d2`. This is
a no-placement statement for these two points only. -/
theorem nonsymmetric_corner_pattern_b_points_not_in_k4 (d1 d2 z0 : ℝ)
    (hsep : 1 < d2 * (32/7 - 2)) :
    ¬ (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0
        ∈ OrourkeSofa.k4CorridorRegion ∧
       nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
          (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CorridorRegion) := by
  intro ⟨h1, h3⟩
  have hh := nonsymmetric_chain_witness_c_corner_b_heights
  have hy1 : (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1
      (1/Real.sqrt 2) 0).2.1 = 1 + (7/8 : ℝ)*1 := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  have hy3 : (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
      (1/Real.sqrt 2) 0).2.1 = 1 + (7/8 : ℝ)*(32/7 - 1) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  have hc1 : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1
      (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CoreRegion := by
    apply nonsymmetric_corridor_middle_height_is_core _ h1
    · rw [hy1]; exact hh.1.1
    · rw [hy1]; exact hh.1.2
  have hc3 : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
      (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CoreRegion := by
    apply nonsymmetric_corridor_middle_height_is_core _ h3
    · rw [hy3]; exact hh.2.1
    · rw [hy3]; exact hh.2.2
  have hz1 : 0 ≤ (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1
      (1/Real.sqrt 2) 0).2.2 := by
    have hc := hc1
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc] at hc
    rcases hc with ⟨_, ⟨_, ⟨hz0, _⟩⟩⟩
    exact hz0
  have hz3 : (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
      (1/Real.sqrt 2) 0).2.2 ≤ 1 := by
    have hc := hc3
    simp only [OrourkeSofa.k4CoreRegion, Set.mem_prod, Set.mem_Icc] at hc
    rcases hc with ⟨_, ⟨_, ⟨_, hz1'⟩⟩⟩
    exact hz1'
  have hz1eq : (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1
      (1/Real.sqrt 2) 0).2.2
      = z0 + d2*1 - (d1/Real.sqrt (d1^2+d2^2))*(1/Real.sqrt 2) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  have hz3eq : (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
      (1/Real.sqrt 2) 0).2.2
      = z0 + d2*(32/7 - 1) - (d1/Real.sqrt (d1^2+d2^2))*(1/Real.sqrt 2) := by
    unfold nonsymmetricBridgeMaterialToWorld
    dsimp
    ring
  rw [hz1eq] at hz1
  rw [hz3eq] at hz3
  linarith [hz1, hz3, hsep]

/-- Composition of the azimuth dichotomy with the conditional corner-marker
filter: for the five-point corner pattern at `k = 7/8`, `D = 32/7`, no compact
connected body in the transported entrance square tube can contain the two
corner markers in the strict wings. This is not a statement about passing
bodies or about the axial contact chain. -/
theorem nonsymmetric_corner_pattern_no_connected_tube_body
    {body : Set OrourkeSofa.K4Point} (d1 d2 z0 : ℝ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hnorm : d1^2 + d2^2 = 15/64)
    (hupper : d1 ≤ Real.sqrt 2 * d2 / Real.sqrt (d1^2+d2^2))
    (hslab : d2 * (32/7 - 2) ≤ 1)
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ OrourkeSofa.k4CorridorRegion)
    (hmaterialSquare : ∀ p, p ∈ body → ∃ station h g,
      p = nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 station h g ∧
        |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerBody : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 0
      (-1/Real.sqrt 2) 0 ∈ body)
    (hupperBody : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7)
      (-1/Real.sqrt 2) 0 ∈ body)
    (hlowerWing : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 0
      (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4LowerStrictWing)
    (hupperWing : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7)
      (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4UpperStrictWing) :
    False := by
  have hmargin := nonsymmetric_corner_pattern_azimuth_dichotomy d1 d2 hd1 hd2 hnorm
    hupper hslab
  have hs_eq : Real.sqrt (d1^2+d2^2) = Real.sqrt 15/8 := by
    rw [hnorm]
    have h : (Real.sqrt 15/8 : ℝ)^2 = 15/64 := by
      calc (Real.sqrt 15/8 : ℝ)^2 = (Real.sqrt 15)^2/8^2 := div_pow _ _ _
        _ = 15/64 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h]
    exact Real.sqrt_sq (by positivity)
  have hs : 0 < Real.sqrt (d1^2+d2^2) := by rw [hs_eq]; positivity
  have hunit : (7/8 : ℝ)^2 + d1^2 + d2^2 = 1 := by
    have hk : (7/8 : ℝ)^2 = 49/64 := by norm_num
    linarith [hnorm, hk]
  exact nonsymmetric_corner_pose_no_connected_tube_body d1 d2 (7/8) (32/7) z0
    hs hunit hd1 hd2 (by norm_num) hbodyCompact hbodyConnected hcorridor
    hmaterialSquare hlowerBody hupperBody hlowerWing hupperWing hmargin

#print axioms nonsymmetric_corner_pattern_q_endpoint
#print axioms nonsymmetric_corner_pattern_q_endpoint_positive
#print axioms nonsymmetric_corner_pattern_q_positive
#print axioms nonsymmetric_corner_pattern_branch_b
#print axioms nonsymmetric_corner_pattern_azimuth_dichotomy
#print axioms nonsymmetric_corner_pattern_b_points_not_in_k4
#print axioms nonsymmetric_corner_pattern_no_connected_tube_body

/-- The strict finite dichotomy for the five-point corner pattern at
`k = 7/8`, `D = 32/7`, packaged as one statement: either the `z`-separation
of the two corner-`B` points exceeds one and those two points cannot both be
placed in the corridor, or the separation is at most one and then the azimuth
dichotomy excludes a compact connected body in the transported entrance square
tube containing the two corner markers. Only this pattern and its corner
markers are covered. -/
theorem nonsymmetric_corner_pattern_finite_dichotomy
    {body : Set OrourkeSofa.K4Point} (d1 d2 z0 : ℝ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (hnorm : d1^2 + d2^2 = 15/64)
    (hupper : d1 ≤ Real.sqrt 2 * d2 / Real.sqrt (d1^2+d2^2))
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (hcorridor : body ⊆ OrourkeSofa.k4CorridorRegion)
    (hmaterialSquare : ∀ p, p ∈ body → ∃ station h g,
      p = nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 station h g ∧
        |h| + |g| ≤ 1 / Real.sqrt 2)
    (hlowerBody : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 0
      (-1/Real.sqrt 2) 0 ∈ body)
    (hupperBody : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7)
      (-1/Real.sqrt 2) 0 ∈ body)
    (hlowerWing : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 0
      (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4LowerStrictWing)
    (hupperWing : nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7)
      (-1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4UpperStrictWing) :
    (1 < d2 * (32/7 - 2) →
      ¬ (nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0
          ∈ OrourkeSofa.k4CorridorRegion ∧
         nonsymmetricBridgeMaterialToWorld d1 d2 (7/8) (32/7) z0 (32/7 - 1)
            (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CorridorRegion)) ∧
    (d2 * (32/7 - 2) ≤ 1 → False) := by
  refine ⟨?_, ?_⟩
  · intro hsep
    exact nonsymmetric_corner_pattern_b_points_not_in_k4 d1 d2 z0 hsep
  · intro hslab
    exact nonsymmetric_corner_pattern_no_connected_tube_body d1 d2 z0 hd1 hd2 hnorm hupper
      hslab hbodyCompact hbodyConnected hcorridor hmaterialSquare hlowerBody hupperBody
      hlowerWing hupperWing

/-- The general first branch recovers the verified witness-`C` no-placement
statement: at `d1 = sqrt 15 / 16`, `d2 = 3 sqrt 5 / 16` the separation is
`27 sqrt 5 / 56 > 1`. -/
theorem nonsymmetric_chain_witness_c_pattern_not_in_k4_from_general (z0 : ℝ) :
    ¬ (nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
          (7/8) (32/7) z0 1 (1/Real.sqrt 2) 0 ∈ OrourkeSofa.k4CorridorRegion ∧
       nonsymmetricBridgeMaterialToWorld (Real.sqrt 15/16) (3*Real.sqrt 5/16)
          (7/8) (32/7) z0 (32/7 - 1) (1/Real.sqrt 2) 0 ∈
          OrourkeSofa.k4CorridorRegion) := by
  apply nonsymmetric_corner_pattern_b_points_not_in_k4 (Real.sqrt 15/16)
    (3*Real.sqrt 5/16) z0
  have hsq : (56/27 : ℝ) < Real.sqrt 5 := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  linarith

#print axioms nonsymmetric_corner_pattern_finite_dichotomy
#print axioms nonsymmetric_chain_witness_c_pattern_not_in_k4_from_general

/- The corner-normal obstruction of `AXIAL_DEFORMATION.md` for a single active
   first or last ordinary edge. If the first ordinary edge is single active, the
   chain starts at a lower corner point `x = 0`, `y = 1` in the limiting
   placement of the opposite-wing contact whose lower endpoint is the chain
   start; if the last ordinary edge is single active, the chain ends at an upper
   corner point `y = 5`, `z = 1`. The lemmas below evaluate these two world
   conditions inside the nonsymmetric bridge family. They do not assert that an
   arbitrary chain endpoint is a corner marker. -/

/-- The lower corner marker has world height one for every pose of the family, so
the corner condition `x = 0`, `y = 1` reduces to its abscissa. -/
theorem nonsymmetric_lower_marker_height (d1 d2 k D z0 : ℝ) :
    (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 0 (-1/Real.sqrt 2) 0).2.1 = 1 := by
  unfold nonsymmetricBridgeMaterialToWorld
  dsimp
  ring

/-- Corner-normal obstruction, first edge: if the first chain point has world
abscissa zero, then the base offset of the pose is determined by the material
coordinates of that point. -/
theorem nonsymmetric_corner_normal_first_point_base_offset
    (d1 d2 k D z0 station h g : ℝ)
    (hcorner : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1 = 0) :
    -(nonsymmetricBridgeBaseX d1 d2 D)
      = d1*station + (d2/Real.sqrt (d1^2+d2^2))*h
          - (k*d1/Real.sqrt (d1^2+d2^2))*g := by
  unfold nonsymmetricBridgeMaterialToWorld at hcorner
  dsimp at hcorner
  linarith [hcorner]

/-- Under the same corner-normal condition the L2 margin of
`nonsymmetric_lower_wall_gauge_exceeds_one` is equivalent to an explicit
inequality in the transverse material coordinates of the chain start. This is
the quantitative transverse condition a new tube-cap has to use at that point. -/
theorem nonsymmetric_corner_normal_first_point_margin_iff
    (d1 d2 k D z0 station h g : ℝ)
    (hs : 0 < Real.sqrt (d1^2+d2^2))
    (hcorner : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1 = 0) :
    max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) <
        -(nonsymmetricBridgeBaseX d1 d2 D) ↔
      max d2 (d1/k) <
        Real.sqrt 2 * (d1*station*Real.sqrt (d1^2+d2^2) + d2*h - k*d1*g) := by
  have hbase := nonsymmetric_corner_normal_first_point_base_offset d1 d2 k D z0
    station h g hcorner
  have hpos : 0 < Real.sqrt 2 * Real.sqrt (d1^2+d2^2) :=
    mul_pos (Real.sqrt_pos.2 (by norm_num)) hs
  rw [hbase, div_lt_iff₀ hpos]
  have hrw : (d1*station + (d2/Real.sqrt (d1^2+d2^2))*h
        - (k*d1/Real.sqrt (d1^2+d2^2))*g) * (Real.sqrt 2 * Real.sqrt (d1^2+d2^2))
      = Real.sqrt 2 * (d1*station*Real.sqrt (d1^2+d2^2) + d2*h - k*d1*g) := by
    field_simp [ne_of_gt hs]
  rw [hrw]

/-- The corner-marker case is incompatible with the corner-normal obstruction of
a single active first edge: if the chain starts at the lower corner marker and
that point sits at the world lower corner `x = 0`, then the base offset is
negative, so the L2 threshold condition cannot hold. Hence the corner-marker
tube-cap cannot be combined with a single active first ordinary edge. -/
theorem nonsymmetric_corner_normal_lower_marker_no_margin
    (d1 d2 k D z0 : ℝ)
    (hd2 : 0 < d2) (hs : 0 < Real.sqrt (d1^2+d2^2))
    (hcorner : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 0 (-1/Real.sqrt 2) 0).1 = 0) :
    ¬ (max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) <
        -(nonsymmetricBridgeBaseX d1 d2 D)) := by
  have hbase := nonsymmetric_corner_normal_first_point_base_offset d1 d2 k D z0 0
    (-1/Real.sqrt 2) 0 hcorner
  have hneg : -(nonsymmetricBridgeBaseX d1 d2 D) < 0 := by
    rw [hbase]
    have hid : d1*(0:ℝ) + (d2/Real.sqrt (d1^2+d2^2))*(-1/Real.sqrt 2)
        - (k*d1/Real.sqrt (d1^2+d2^2))*(0:ℝ)
        = -(d2/(Real.sqrt 2 * Real.sqrt (d1^2+d2^2))) := by ring
    rw [hid]
    have hden : 0 < Real.sqrt 2 * Real.sqrt (d1^2+d2^2) :=
      mul_pos (Real.sqrt_pos.2 (by norm_num)) hs
    have hpos : 0 < d2/(Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) := div_pos hd2 hden
    linarith [hpos]
  have hden' : 0 ≤ Real.sqrt 2 * Real.sqrt (d1^2+d2^2) :=
    (mul_pos (Real.sqrt_pos.2 (by norm_num)) hs).le
  have hnonneg : 0 ≤ max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) :=
    div_nonneg (le_trans (le_of_lt hd2) (le_max_left d2 (d1/k))) hden'
  intro h
  linarith [h, hneg, hnonneg]

/-- Corner-normal obstruction, last edge: the upper corner condition `y = 5` is
the height-four bridge relation `k*D = 4` for the upper corner marker. -/
theorem nonsymmetric_corner_normal_upper_marker_height (d1 d2 k D z0 : ℝ)
    (hheight : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 D (-1/Real.sqrt 2) 0).2.1 = 5) :
    k * D = 4 := by
  unfold nonsymmetricBridgeMaterialToWorld at hheight
  dsimp at hheight
  linarith [hheight]

/-- The upper corner condition `z = 1` only fixes the `z`-translation `z0`
of the pose. Since the L2 margin does not depend on `z0`, the corner-normal
obstruction at a single active last ordinary edge does not constrain that
margin. -/
theorem nonsymmetric_corner_normal_upper_marker_z0 (d1 d2 k D z0 : ℝ)
    (hz : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 D (-1/Real.sqrt 2) 0).2.2 = 1) :
    z0 = 1 - d2*D - (d1/Real.sqrt (d1^2+d2^2))*(1/Real.sqrt 2) := by
  unfold nonsymmetricBridgeMaterialToWorld at hz
  dsimp at hz
  have hid : z0 + d2*D - (d1/Real.sqrt (d1^2+d2^2))*(-1/Real.sqrt 2)
      - (k*d2/Real.sqrt (d1^2+d2^2))*(0:ℝ)
      = z0 + d2*D + (d1/Real.sqrt (d1^2+d2^2))*(1/Real.sqrt 2) := by ring
  rw [hid] at hz
  linarith [hz]

#print axioms nonsymmetric_lower_marker_height
#print axioms nonsymmetric_corner_normal_first_point_base_offset
#print axioms nonsymmetric_corner_normal_first_point_margin_iff
#print axioms nonsymmetric_corner_normal_lower_marker_no_margin
#print axioms nonsymmetric_corner_normal_upper_marker_height
#print axioms nonsymmetric_corner_normal_upper_marker_z0

/-- Scaled transverse estimate used by the corner-normal obstruction: if
`s*|H| + k*|S| ≤ s`, then `d1*S + s*d2*H ≤ s * max d2 (d1/k)`. -/
theorem nonsymmetric_corner_normal_transverse_bound (d1 d2 k s H S : ℝ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hk : 0 < k) (hs : 0 < s)
    (hH : s*|H| + k*|S| ≤ s) :
    d1*S + s*d2*H ≤ s * max d2 (d1/k) := by
  have hsH : s*H ≤ s*|H| := mul_le_mul_of_nonneg_left (le_abs_self H) hs.le
  rcases le_or_gt d1 (k*d2) with hdk | hdk
  · have hmax : max d2 (d1/k) = d2 :=
      max_eq_left ((div_le_iff₀ hk).mpr (by linarith [hdk]))
    rw [hmax]
    rcases le_or_gt S 0 with hS | hS
    · have habs : |S| = -S := abs_of_nonpos hS
      have hH' : s*|H| - k*S ≤ s := by
        calc s*|H| - k*S = s*|H| + k*|S| := by rw [habs]; ring
          _ ≤ s := hH
      have h2 : s*H ≤ s + k*S := by linarith [hsH, hH']
      have h3 : d2*(s*H) ≤ d2*(s + k*S) := mul_le_mul_of_nonneg_left h2 hd2
      have h3' : s*d2*H ≤ d2*(s + k*S) := by
        linarith [h3, (by ring : d2*(s*H) = s*d2*H)]
      have h4 : d1*S + s*d2*H ≤ d1*S + d2*(s + k*S) := by linarith [h3']
      have hid : d1*S + d2*(s + k*S) = s*d2 + S*(d1 + k*d2) := by ring
      rw [hid] at h4
      have h5 : S*(d1 + k*d2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hS (by linarith [mul_nonneg hk.le hd2])
      linarith [h4, h5]
    · have habs : |S| = S := abs_of_nonneg hS.le
      have hH' : s*|H| + k*S ≤ s := by
        calc s*|H| + k*S = s*|H| + k*|S| := by rw [habs]
          _ ≤ s := hH
      have h2 : s*H ≤ s - k*S := by linarith [hsH, hH']
      have h3 : d2*(s*H) ≤ d2*(s - k*S) := mul_le_mul_of_nonneg_left h2 hd2
      have h3' : s*d2*H ≤ d2*(s - k*S) := by
        linarith [h3, (by ring : d2*(s*H) = s*d2*H)]
      have h4 : d1*S + s*d2*H ≤ d1*S + d2*(s - k*S) := by linarith [h3']
      have hid : d1*S + d2*(s - k*S) = s*d2 + S*(d1 - k*d2) := by ring
      rw [hid] at h4
      have h5 : S*(d1 - k*d2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hS.le (by linarith [hdk])
      linarith [h4, h5]
  · have hmax : max d2 (d1/k) = d1/k :=
      max_eq_right ((le_div_iff₀ hk).mpr (by linarith [hdk]))
    rw [hmax]
    rcases le_or_gt S 0 with hS | hS
    · have habs : |S| = -S := abs_of_nonpos hS
      have hH' : s*|H| - k*S ≤ s := by
        calc s*|H| - k*S = s*|H| + k*|S| := by rw [habs]; ring
          _ ≤ s := hH
      have h2 : s*H ≤ s + k*S := by linarith [hsH, hH']
      have h3 : d2*(s*H) ≤ d2*(s + k*S) := mul_le_mul_of_nonneg_left h2 hd2
      have h3' : s*d2*H ≤ d2*(s + k*S) := by
        linarith [h3, (by ring : d2*(s*H) = s*d2*H)]
      have h4 : d1*S + s*d2*H ≤ d1*S + d2*(s + k*S) := by linarith [h3']
      have hid : d1*S + d2*(s + k*S) = s*d2 + S*(d1 + k*d2) := by ring
      rw [hid] at h4
      have h5 : S*(d1 + k*d2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hS (by linarith [mul_nonneg hk.le hd2])
      have h6 : d1*S + s*d2*H ≤ s*d2 := by linarith [h4, h5]
      have h7 : s*d2 ≤ s*(d1/k) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mpr (by linarith [hdk])) hs.le
      linarith [h6, h7]
    · have habs : |S| = S := abs_of_nonneg hS.le
      have hH' : s*|H| + k*S ≤ s := by
        calc s*|H| + k*S = s*|H| + k*|S| := by rw [habs]
          _ ≤ s := hH
      have h2 : s*H ≤ s - k*S := by linarith [hsH, hH']
      have h3 : d2*(s*H) ≤ d2*(s - k*S) := mul_le_mul_of_nonneg_left h2 hd2
      have h3' : s*d2*H ≤ d2*(s - k*S) := by
        linarith [h3, (by ring : d2*(s*H) = s*d2*H)]
      have h4 : d1*S + s*d2*H ≤ d1*S + d2*(s - k*S) := by linarith [h3']
      have hid : d1*S + d2*(s - k*S) = s*d2 + S*(d1 - k*d2) := by ring
      rw [hid] at h4
      have h5 : k*S ≤ s := by
        have h0 : 0 ≤ s*|H| := mul_nonneg hs.le (abs_nonneg H)
        linarith [hH', h0]
      have h6 : S ≤ s/k := (le_div_iff₀ hk).mpr (by linarith [h5])
      have h7 : S*(d1 - k*d2) ≤ (s/k)*(d1 - k*d2) :=
        mul_le_mul_of_nonneg_right h6 (by linarith [hdk])
      have hid2 : s*d2 + (s/k)*(d1 - k*d2) = s*(d1/k) := by
        field_simp [ne_of_gt hk]
        ring
      linarith [h4, h7, hid2]

/-- Strengthened corner-normal obstruction, valid for chains of any length. If a
material point of the entrance square `|h| + |g| ≤ 1/sqrt 2` has world image at
the lower corner `x = 0`, `y = 1`, then the L2 threshold condition fails: the
base offset is at most `max d2 (d1/k) / (sqrt 2 * s)`. Consequently a single
active first ordinary edge closes the L2/L3 route for one-, two- and three-edge
chains as well. This does not assert that an arbitrary chain endpoint is a
corner marker. -/
theorem nonsymmetric_corner_normal_first_point_no_margin
    (d1 d2 k D z0 station h g : ℝ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hk : 0 < k)
    (hs : 0 < Real.sqrt (d1^2+d2^2))
    (hunit : k^2 + d1^2 + d2^2 = 1)
    (hsquare : |h| + |g| ≤ 1 / Real.sqrt 2)
    (hx : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).1 = 0)
    (hy : (nonsymmetricBridgeMaterialToWorld d1 d2 k D z0 station h g).2.1 = 1) :
    ¬ (max d2 (d1/k) / (Real.sqrt 2 * Real.sqrt (d1^2+d2^2)) <
        -(nonsymmetricBridgeBaseX d1 d2 D)) := by
  intro hmargin
  set s : ℝ := Real.sqrt (d1^2+d2^2)
  have hs2 : s^2 = d1^2 + d2^2 := Real.sq_sqrt (by positivity)
  have hunit' : s^2 + k^2 = 1 := by linarith [hs2, hunit]
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hy' : k*station + s*g = 0 := by
    unfold nonsymmetricBridgeMaterialToWorld at hy
    dsimp at hy
    linarith [hy]
  have hiff := nonsymmetric_corner_normal_first_point_margin_iff d1 d2 k D z0 station h g
    hs hx
  have h1 : max d2 (d1/k) < Real.sqrt 2 * (d1*station*s + d2*h - k*d1*g) := hiff.mp hmargin
  have h2 := mul_lt_mul_of_pos_right h1 hs
  have hid1 : Real.sqrt 2 * (d1*station*s + d2*h - k*d1*g) * s
      = Real.sqrt 2 * (d1*station*s^2 + d2*h*s - k*d1*(s*g)) := by ring
  have hid2 : Real.sqrt 2 * (d1*station*s^2 + d2*h*s - k*d1*(s*g))
      = Real.sqrt 2 * (d1*station*s^2 + d2*h*s + k*d1*(k*station)) := by
    rw [show s*g = -(k*station) by linarith [hy']]
    ring
  have hid3 : Real.sqrt 2 * (d1*station*s^2 + d2*h*s + k*d1*(k*station))
      = d1*(Real.sqrt 2*station) + s*d2*(Real.sqrt 2*h) := by
    calc Real.sqrt 2 * (d1*station*s^2 + d2*h*s + k*d1*(k*station))
        = Real.sqrt 2 * (d1*station*(s^2 + k^2) + d2*h*s) := by ring
      _ = Real.sqrt 2 * (d1*station*1 + d2*h*s) := by rw [hunit']
      _ = d1*(Real.sqrt 2*station) + s*d2*(Real.sqrt 2*h) := by ring
  have h2' : s * max d2 (d1/k) < d1*(Real.sqrt 2*station) + s*d2*(Real.sqrt 2*h) := by
    linarith [h2, hid1, hid2, hid3,
      (by ring : max d2 (d1/k) * s = s * max d2 (d1/k))]
  have habsH : |Real.sqrt 2*h| = Real.sqrt 2*|h| := by rw [abs_mul, abs_of_pos hsq2]
  have habsS : |Real.sqrt 2*station| = Real.sqrt 2*|station| := by
    rw [abs_mul, abs_of_pos hsq2]
  have habsg : s*|g| = k*|station| := by
    have h1' : |s*g| = |-(k*station)| :=
      congrArg abs (by linarith [hy'] : s*g = -(k*station))
    rw [abs_mul, abs_of_pos hs, abs_neg, abs_mul, abs_of_pos hk] at h1'
    linarith [h1']
  have hinv : Real.sqrt 2 * (1/Real.sqrt 2) = 1 := by field_simp [hsq2.ne']
  have hsq3 : Real.sqrt 2 * s * (|h| + |g|) ≤ Real.sqrt 2 * s * (1/Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left hsquare (by positivity)
  have hsq4 : Real.sqrt 2 * s * (|h| + |g|) ≤ s := by
    have hid4 : Real.sqrt 2 * s * (1/Real.sqrt 2) = s := by
      calc Real.sqrt 2 * s * (1/Real.sqrt 2) = s * (Real.sqrt 2 * (1/Real.sqrt 2)) := by ring
        _ = s * 1 := by rw [hinv]
        _ = s := by ring
    linarith [hsq3, hid4]
  have hHbound : s*|Real.sqrt 2*h| + k*|Real.sqrt 2*station| ≤ s := by
    calc s*|Real.sqrt 2*h| + k*|Real.sqrt 2*station|
        = s*(Real.sqrt 2*|h|) + k*(Real.sqrt 2*|station|) := by rw [habsH, habsS]
      _ = Real.sqrt 2*s*|h| + Real.sqrt 2*k*|station| := by ring
      _ = Real.sqrt 2*s*|h| + Real.sqrt 2*(s*|g|) := by rw [habsg]; ring
      _ = Real.sqrt 2*s*(|h| + |g|) := by ring
      _ ≤ s := hsq4
  have hbound := nonsymmetric_corner_normal_transverse_bound d1 d2 k s
    (Real.sqrt 2*h) (Real.sqrt 2*station) hd1 hd2 hk hs hHbound
  linarith [h2', hbound]

#print axioms nonsymmetric_corner_normal_transverse_bound
#print axioms nonsymmetric_corner_normal_first_point_no_margin

/-- The support functional `s+w_3·v` of edge 3 on the five marked points
of the finite configuration, with transverse positions `A,B,B,B,A` at the
stations `0,1,16/7,25/7,32/7`. This replays the third row of the table in
AXIAL_DEFORMATION.md. -/
theorem five_point_edge3_support_values :
    (0 : ℝ) + (4/7)*(-(1/2)) - (4/7)*(1/2) = -4/7 ∧
    (1 : ℝ) + (4/7)*(1/2) - (4/7)*(-(1/2)) = 11/7 ∧
    (16/7 : ℝ) + (4/7)*(1/2) - (4/7)*(-(1/2)) = 20/7 ∧
    (25/7 : ℝ) + (4/7)*(1/2) - (4/7)*(-(1/2)) = 29/7 ∧
    (32/7 : ℝ) + (4/7)*(-(1/2)) - (4/7)*(1/2) = 28/7 := by
  norm_num

/-- The support functional `s+w_2·v` of edge 2 on the same five marked
points, replaying the second row of that table. -/
theorem five_point_edge2_support_values :
    (0 : ℝ) - (4/7)*(-(1/2)) + (4/7)*(1/2) = 4/7 ∧
    (1 : ℝ) - (4/7)*(1/2) + (4/7)*(-(1/2)) = 3/7 ∧
    (16/7 : ℝ) - (4/7)*(1/2) + (4/7)*(-(1/2)) = 12/7 ∧
    (25/7 : ℝ) - (4/7)*(1/2) + (4/7)*(-(1/2)) = 21/7 ∧
    (32/7 : ℝ) - (4/7)*(-(1/2)) + (4/7)*(1/2) = 36/7 := by
  norm_num

/-- The lower support choice on edge 3 is impossible for the station pattern
`0,1,16/7,25/7,32/7` with slope `w_3=(4/7,-4/7)`, whatever transverse
position the third marked point has inside the entrance square. A lower
support makes the tail of edge 3, the third marked point, a global minimizer
of `s+w_3·v` on the body, so its value cannot exceed the value at the first
marked point `(0,A)`, which is a material point of the same body. But every
entrance-square point at station `16/7` has value at least `12/7`, while
the first marked point has value `-4/7`. Only the two square bounds used in
the estimate are assumed. Consequently the support word `LLLU` is not
realizable by this station pattern. -/
theorem five_point_edge3_lower_support_excluded
    (y z : ℝ)
    (hy : -(1/2 : ℝ) ≤ y) (hz : z ≤ 1/2)
    (hLower : (16/7 : ℝ) + (4/7)*y - (4/7)*z ≤
      (0 : ℝ) + (4/7)*(-(1/2)) - (4/7)*(1/2)) : False := by
  have h1 : (12/7 : ℝ) ≤ (16/7 : ℝ) + (4/7)*y - (4/7)*z := by linarith
  have h2 : (0 : ℝ) + (4/7)*(-(1/2)) - (4/7)*(1/2) = -4/7 := by norm_num
  linarith

/-- The upper support choice on edge 2 is impossible for the same station
pattern with slope `w_2=(-4/7,4/7)`. An upper support makes the head of
edge 2, the third marked point, a global maximizer of `s+w_2·v`, so its
value cannot be smaller than the value at the fifth marked point `(32/7,A)`.
But every entrance-square point at station `16/7` has value at most `20/7`,
while the fifth marked point has value `36/7`. Consequently the support word
`LUUU` is not realizable by this station pattern. -/
theorem five_point_edge2_upper_support_excluded
    (y z : ℝ)
    (hy : -(1/2 : ℝ) ≤ y) (hz : z ≤ 1/2)
    (hUpper : (32/7 : ℝ) - (4/7)*(-(1/2)) + (4/7)*(1/2) ≤
      (16/7 : ℝ) - (4/7)*y + (4/7)*z) : False := by
  have h1 : (16/7 : ℝ) - (4/7)*y + (4/7)*z ≤ 20/7 := by linarith
  have h2 : (32/7 : ℝ) - (4/7)*(-(1/2)) + (4/7)*(1/2) = 36/7 := by norm_num
  linarith

/-- For the station pattern of the finite configuration and the slopes
`w_2=(-4/7,4/7)`, `w_3=(4/7,-4/7)`, the two support words `LLLU` and
`LUUU` are both impossible, whatever transverse positions the marked points
have inside the entrance square. The first disjunct is the lower support of
edge 3 at its tail, the second is the upper support of edge 2 at its head;
both ends are the third marked point. Hence only `LLUU` remains, and that
word is the one handled by `support_transition_extra_point_excluded`. -/
theorem five_point_support_words_only_lluu
    (y z : ℝ)
    (hy : -(1/2 : ℝ) ≤ y) (hz : z ≤ 1/2)
    (hWord : ((16/7 : ℝ) + (4/7)*y - (4/7)*z ≤
        (0 : ℝ) + (4/7)*(-(1/2)) - (4/7)*(1/2)) ∨
      ((32/7 : ℝ) - (4/7)*(-(1/2)) + (4/7)*(1/2) ≤
        (16/7 : ℝ) - (4/7)*y + (4/7)*z)) : False := by
  rcases hWord with h | h
  · exact five_point_edge3_lower_support_excluded y z hy hz h
  · exact five_point_edge2_upper_support_excluded y z hy hz h

/-- The station reversal `s ↦ 32/7 - s` turns the upper support inequality
of edge 3 into the lower support inequality of edge 2, because
`32/7-29/7=3/7` is exactly the edge-2 value at the second marked point.
Applying the witness lemma at the reversed station therefore excludes the
reversed individual elbow test of the original edge 3. This is a statement
about the reflected transition pair `(2',3')`, not about the pairs `(3,4)`
or `(1,2)` of the words `LLLU` and `LUUU`. -/
theorem support_transition_extra_point_excluded_reflected
    (y z station a b : ℝ)
    (hy0 : -(1/2 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : -(1/2 : ℝ) ≤ z) (hz1 : z ≤ 1/2)
    (hEdge2Support : 3/7 ≤ station - (4/7)*y + (4/7)*z)
    (ha : 0 ≤ a) (hunit : a^2+b^2=1) :
    Real.sqrt 2 * (a*((4/9)*((32/7 - station) - 16/7) - (7/9)*((1-y+z)/2))
      + |b| * |(y+z)/2|) < 1 := by
  have h : (32/7 - station) + (4/7)*y - (4/7)*z ≤ 29/7 := by linarith [hEdge2Support]
  exact support_transition_extra_point_excluded y z (32/7 - station) a b
    hy0 hy1 hz0 hz1 h ha hunit
#print axioms five_point_edge3_support_values
#print axioms five_point_edge2_support_values
#print axioms five_point_edge3_lower_support_excluded
#print axioms five_point_edge2_upper_support_excluded
#print axioms five_point_support_words_only_lluu
#print axioms support_transition_extra_point_excluded_reflected

end OrourkeSofa.Stress
