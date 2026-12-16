import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

namespace OrourkeSofa

/-- Changing lower-wing membership forces contact with the wall at an
allowed height. The wall disjunction alone suffices. -/
theorem lower_wing_crossing {lo hi : ℝ} {x y : ℝ → ℝ} (ht : lo ≤ hi)
    (hx : ContinuousOn x (Set.Icc lo hi)) (hy : ContinuousOn y (Set.Icc lo hi))
    (wall : ∀ t ∈ Set.Icc lo hi, 0 ≤ x t ∨ y t ≤ 1)
    (ends : (x lo < 0 ∧ 0 ≤ x hi) ∨ (x hi < 0 ∧ 0 ≤ x lo)) :
    ∃ t ∈ Set.Icc lo hi, x t = 0 ∧ y t ≤ 1 := by
  let f : ℝ → ℝ := fun t => -x t - max (y t - 1) 0
  have hg : ContinuousOn (fun t => max (y t - 1) 0) (Set.Icc lo hi) :=
    (hy.sub continuousOn_const).sup continuousOn_const
  have hf : ContinuousOn f (Set.Icc lo hi) := hx.neg.sub hg
  have fpos (t : ℝ) (hm : t ∈ Set.Icc lo hi) (h : x t < 0) : 0 < f t := by
    have hy' := (wall t hm).resolve_left (not_le.mpr h)
    dsimp [f]
    rw [max_eq_right (sub_nonpos.mpr hy'), sub_zero]
    linarith
  have fnonpos (t : ℝ) (h : 0 ≤ x t) : f t ≤ 0 := by
    have hm : 0 ≤ max (y t - 1) 0 := le_max_right _ _
    dsimp [f]
    linarith
  have hroot : ∃ t ∈ Set.Icc lo hi, f t = 0 := by
    rcases ends with ⟨hl, hr⟩ | ⟨hr, hl⟩
    · exact intermediate_value_Icc' ht hf
        ⟨fnonpos hi hr, (fpos lo (Set.left_mem_Icc.mpr ht) hl).le⟩
    · exact intermediate_value_Icc ht hf
        ⟨fnonpos lo hl, (fpos hi (Set.right_mem_Icc.mpr ht) hr).le⟩
  obtain ⟨t, hm, hzero⟩ := hroot
  change -x t - max (y t - 1) 0 = 0 at hzero
  have hlimit : 0 ≤ max (y t - 1) 0 := le_max_right _ _
  have hmax : y t - 1 ≤ max (y t - 1) 0 := le_max_left _ _
  rcases wall t hm with ht' | ht'
  · exact ⟨t, hm, by linarith, by linarith⟩
  · rw [max_eq_right (sub_nonpos.mpr ht')] at hzero
    exact ⟨t, hm, by linarith, ht'⟩

/-- Fixed material anchors rule out a membership change if either
translation-independent displacement exceeds one at every possible time. -/
theorem lower_wing_no_switch {lo hi : ℝ} {x y xb ya : ℝ → ℝ} (ht : lo ≤ hi)
    (hx : ContinuousOn x (Set.Icc lo hi)) (hy : ContinuousOn y (Set.Icc lo hi))
    (wall : ∀ t ∈ Set.Icc lo hi, 0 ≤ x t ∨ y t ≤ 1)
    (outer : ∀ t ∈ Set.Icc lo hi, xb t ≤ 1 ∧ 0 ≤ ya t)
    (blocked : ∀ t ∈ Set.Icc lo hi, 1 < xb t - x t ∨ 1 < y t - ya t) :
    x lo < 0 ↔ x hi < 0 := by
  have nochange : ¬ ((x lo < 0 ∧ 0 ≤ x hi) ∨ (x hi < 0 ∧ 0 ≤ x lo)) := by
    intro ends
    obtain ⟨t, hm, hxt, hyt⟩ := lower_wing_crossing ht hx hy wall ends
    obtain ⟨hxb, hya⟩ := outer t hm
    rcases blocked t hm with h | h <;> linarith
  constructor
  · intro h
    by_contra! hn
    exact nochange (Or.inl ⟨h, hn⟩)
  · intro h
    by_contra! hn
    exact nochange (Or.inr ⟨h, hn⟩)

/-- The two possible aperture displacements are equivalent to membership
in an interval on a line with positive lateral and height components. -/
theorem lower_aperture_station_iff (s sa sb u k dx dy : ℝ) (hu : 0 < u) (hk : 0 < k) :
    (u * (sb - s) + dx ≤ 1 ∧ k * (s - sa) + dy ≤ 1) ↔
      (sb + (dx - 1) / u ≤ s ∧ s ≤ sa + (1 - dy) / k) := by
  have hx : u * (sb - s) + dx ≤ 1 ↔ sb + (dx - 1) / u ≤ s := calc
    _ ↔ dx - 1 ≤ (s - sb) * u := by constructor <;> intro h <;> nlinarith only [h]
    _ ↔ (dx - 1) / u ≤ s - sb := (div_le_iff₀ hu).symm
    _ ↔ _ := by constructor <;> intro h <;> linarith only [h]
  have hy : k * (s - sa) + dy ≤ 1 ↔ s ≤ sa + (1 - dy) / k := calc
    _ ↔ (s - sa) * k ≤ 1 - dy := by constructor <;> intro h <;> nlinarith only [h]
    _ ↔ s - sa ≤ (1 - dy) / k := (le_div_iff₀ hk).symm
    _ ↔ _ := by constructor <;> intro h <;> linarith only [h]
  exact and_congr hx hy

/-- On a line, continuous forbidden intervals that are nonempty throughout
cover the interval between their outermost endpoints. -/
theorem swept_lower_gap {lo hi s : ℝ} {left right : ℝ → ℝ} (ht : lo ≤ hi)
    (hl : ContinuousOn left (Set.Icc lo hi))
    (hr : ContinuousOn right (Set.Icc lo hi))
    (gap : ∀ t ∈ Set.Icc lo hi, left t < right t)
    (start : left lo < s) (finish : s < right hi) :
    ∃ t ∈ Set.Icc lo hi, left t < s ∧ s < right t := by
  by_cases hfirst : s < right lo
  · exact ⟨lo, Set.left_mem_Icc.mpr ht, start, hfirst⟩
  by_cases hlast : left hi < s
  · exact ⟨hi, Set.right_mem_Icc.mpr ht, hlast, finish⟩
  let middle : ℝ → ℝ := fun t => (left t + right t) / 2
  have hmiddle : ContinuousOn middle (Set.Icc lo hi) :=
    (hl.add hr).div_const 2
  have hbounds : s ∈ Set.Icc (middle lo) (middle hi) := by
    change (left lo + right lo) / 2 ≤ s ∧ s ≤ (left hi + right hi) / 2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, hm, hc⟩ := intermediate_value_Icc ht hmiddle hbounds
  change (left t + right t) / 2 = s at hc
  exact ⟨t, hm, by linarith [gap t hm], by linarith [gap t hm]⟩

/-- A measurable part of the common mask excluded by the continuous
motion can be subtracted from the volume bound. -/
theorem volume_after_mask_exclusion {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) {B S D : Set X} (hBS : B ⊆ S) (hDS : D ⊆ S)
    (hBD : Disjoint B D) (hD : MeasurableSet D) (hfin : μ D ≠ ⊤) :
    μ B ≤ μ S - μ D := by
  calc
    μ B ≤ μ (S \ D) := MeasureTheory.measure_mono (fun p hp =>
      ⟨hBS hp, fun hd => Set.disjoint_left.1 hBD hp hd⟩)
    _ = μ S - μ D := MeasureTheory.measure_sdiff hDS hD.nullMeasurableSet hfin

/-- With a fixed perpendicular slab normal, an outer-wall witness
protects a material line when its transverse offset is below the
stated secant threshold. -/
theorem wing_threshold_secant {r r' d : ℝ} (hr : r' ≤ r)
    (hd : d ≤ r' / Real.sqrt (1 + r'^2)) :
    d * (r - r') ≤ Real.sqrt (1 + r^2) - Real.sqrt (1 + r'^2) := by
  have hsq : Real.sqrt (1 + r^2)^2 = 1 + r^2 :=
    Real.sq_sqrt (by positivity)
  have hsq' : Real.sqrt (1 + r'^2)^2 = 1 + r'^2 :=
    Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt (1 + r'^2) := Real.sqrt_pos.2 (by positivity)
  have hprod : 1 + r*r' ≤ Real.sqrt (1 + r^2) * Real.sqrt (1 + r'^2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hpos.le)
    rw [mul_pow, hsq, hsq']
    nlinarith only [sq_nonneg (r - r')]
  have hscaled := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).mp hd) (sub_nonneg.mpr hr)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hscaled, hsq', hprod]

theorem varying_slab_wing_margins :
    ((1415/1000 : ℝ) * (1+4*(4/25)) + (4124/1000)*(4/25)) / (987/1000)^3 < 16/5 ∧
    ((1415/1000 : ℝ) * (4+4/25)) / (987/1000) < 6 ∧
    (1/50 : ℝ) - (16/5+6)/1000 = 27/2500 := by
  norm_num

theorem invariant_roll_interpolation_margin :
    (4969/5000 : ℝ)^2*82 < 81 ∧
    (31/5000 : ℝ)*(41/25)*(1415/1000)/2 < 9/1250 := by
  norm_num

theorem positive_pitch_outer_station {s sx z p : ℝ}
    (hp : 0 < p) (h : 0 ≤ z+p*(s-sx)) :
    sx-z/p ≤ s := by
  have hwidth : sx-s ≤ z/p := (le_div_iff₀ hp).2 (by nlinarith only [h])
  linarith only [hwidth]

theorem negative_pitch_outer_station {s sx z p : ℝ}
    (hp : 0 < p) (h : z-p*(s-sx) ≤ 1) :
    sx-(1-z)/p ≤ s := by
  have hwidth : sx-s ≤ (1-z)/p := (le_div_iff₀ hp).2 (by nlinarith only [h])
  linarith only [hwidth]

theorem outer_wall_capacity_margins :
    (987/1000 : ℝ)^2*(287/100)^2 > 8 ∧
    (23/10 : ℝ) < 118120819628237289391157/51062096842150290000000 ∧
    (118120819628237289391157 : ℝ)/51062096842150290000000 < 2314/1000 := by
  norm_num

theorem zero_pitch_wing_margins :
    (58/25 : ℝ) - 23078586244/10^10 > 3/250 ∧
    6*(3/250 : ℝ) = 9/125 ∧
    2*(1/20 : ℝ)*(43/50)*(3/250) > (32/1000)^2 ∧
    (1/20 : ℝ)*(2*(43/50)-511/1000-81/1000) + 32/1000-1415/10^6 > 43/500 ∧
    (1/20 : ℝ)*(4*(43/50)-81/1000) + 32/1000-1415/10^6 > 99/500 ∧
    -(163/1000 : ℝ)*(162/1000) + 32/1000-1415/10^6 > 4/1000 := by
  norm_num

theorem zero_pitch_upper_height_margins :
    let d := fun (a u : ℝ) => a*(u+101/1000)+1415/10^6
    let l := 1/20
    let h := 163/1000
    let u₀ := 1/5
    let u₁ := 11/25
    (d l u₀)^2 < 2*l*(43/50)*(3/250) ∧
    (d h u₀)^2 < 2*h*(43/50)*(3/250) ∧
    (d l u₀)^3 < (774/12500)*l^2*u₀ ∧
    (d l u₁)^3 < (774/12500)*l^2*u₁ ∧
    (d h u₀)^3 < (774/12500)*h^2*u₀ ∧
    (d h u₁)^3 < (774/12500)*h^2*u₁ := by
  norm_num

theorem zero_pitch_small_earlier_pitch_margins :
    let d := fun a : ℝ => (586/1000)*a+a^2/2+1415/10^6
    (d (1/2000))^2 < 2*(1/2000)*(43/50)*(3/250) ∧
    (d (1/20))^2 < 2*(1/20)*(43/50)*(3/250) := by
  norm_num

theorem negative_pitch_wing_margins :
    let l : ℝ := 1/20
    let h : ℝ := 294/1000
    let d₂ := fun a : ℝ => (3/50)*a+a^2/2+3/2000
    let d₃ := fun a : ℝ => (81/1000)*a+a^2/2+3/2000
    (23078586244/10^10 : ℝ)+41/10000+1/125 = 23199586244/10^10 ∧
    (987/1000 : ℝ)*(992/1000)-(4/25)*(3/25) > 959/1000 ∧
    ((4/25 : ℝ)+(3/25)/(992/1000))/(959/1000) < h ∧
    (1415/10^6 : ℝ)/(959/1000) < 3/2000 ∧
    (262/10000 : ℝ)^2 < 2*l*(43/50)*(1/125) ∧
    l*(2*(43/50)-511/1000-h/2)+262/10000-3/2000 > 77/1000 ∧
    l*(4*(43/50)-h/2)+262/10000-3/2000 > 189/1000 ∧
    (d₂ l)^2 < 2*l*(43/50)*(1/125) ∧
    (d₂ h)^2 < 2*h*(43/50)*(1/125) ∧
    (d₃ l)^3 < 6*l^2*(43/50)*(49/100)*(1/125) ∧
    (d₃ h)^3 < 6*h^2*(43/50)*(49/100)*(1/125) := by
  norm_num

theorem matched_direction_wing_margins :
    let l : ℝ := 1/100
    let h : ℝ := 294/1000
    let d₂ := fun a : ℝ => (3/50)*a+a^2/2
    let d₃ := fun a : ℝ => (81/1000)*a+a^2/2
    (23078586244/10^10 : ℝ)+(10/7)*(13/1000)*(1/6)/(1987/1000) < 4619/2000 ∧
    (4619/2000 : ℝ)+1/100 = 4639/2000 ∧
    (131/10000 : ℝ)^2 < 2*l*(43/50)*(1/100) ∧
    l*(2*(43/50)-511/1000-h/2)+131/10000 > 23/1000 ∧
    l*(4*(43/50)-h/2)+131/10000 > 23/500 ∧
    (d₂ l)^2 < 2*l*(43/50)*(1/100) ∧
    (d₂ h)^2 < 2*h*(43/50)*(1/100) ∧
    (d₃ l)^3 < 6*l^2*(43/50)*(49/100)*(1/100) ∧
    (d₃ h)^3 < 6*h^2*(43/50)*(49/100)*(1/100) := by
  norm_num

theorem earlier_bisector_wing_margins :
    let l : ℝ := 1/50
    let h : ℝ := 163/1000
    let d := fun a : ℝ => a/20+a^2/2
    1-(3/25 : ℝ)^2/(1+43/50)-h*(3/25) > 97/100 ∧
    (1/2 : ℝ)-(12/25+3/25)/(1+43/50)-h > 0 ∧
    (23078586244/10^10 : ℝ)+41/10000+3/500 < 1159/500 ∧
    6*(3/500 : ℝ) = 9/250 ∧
    (141/10000 : ℝ)^2 < 2*(97/100)*(43/50)*l*(3/500) ∧
    l*(4*(43/50)-h/2)+141/10000 > 81/1000 ∧
    (d l)^2 < 2*(97/100)*(43/50)*l*(3/500) ∧
    (d h)^2 < 2*(97/100)*(43/50)*h*(3/500) ∧
    (459/1000 : ℝ)^2 < 1-(22/25)^2-(3/25)^2 ∧
    (511/1000 : ℝ)*(9/1000)*399 < 1+43/50-(9/1000)^2 := by
  norm_num

/-- The tetrahedral headroom and the linear height term use the same
slab coefficient. Their sum is bounded below by its two endpoint values. -/
theorem tetrahedral_headroom_endpoint_bound {lo hi t c a : ℝ}
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 ≤ a) :
    min (lo*c + a*lo^(2/3 : ℝ)) (hi*c + a*hi^(2/3 : ℝ)) ≤
      (t*lo + (1-t)*hi)*c + a*(t*lo + (1-t)*hi)^(2/3 : ℝ) := by
  let m := min (lo*c + a*lo^(2/3 : ℝ)) (hi*c + a*hi^(2/3 : ℝ))
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hl : m ≤ lo*c + a*lo^(2/3 : ℝ) := min_le_left _ _
  have hh : m ≤ hi*c + a*hi^(2/3 : ℝ) := min_le_right _ _
  have hJ := (Real.concaveOn_rpow (p := (2/3 : ℝ)) (by norm_num) (by norm_num)).2
    (show lo ∈ Set.Ici 0 from hlo) (show hi ∈ Set.Ici 0 from hhi)
    ht h1 (by ring : t + (1-t) = 1)
  simp only [smul_eq_mul] at hJ
  have hJ' := mul_le_mul_of_nonneg_left hJ ha
  have hl' := mul_le_mul_of_nonneg_left hl ht
  have hh' := mul_le_mul_of_nonneg_left hh h1
  change m ≤ _
  nlinarith only [hl', hh', hJ']

/-- Invert the two lower transverse bounds into a minimum permitted height. -/
theorem zero_pitch_height_from_floors {z c low high k y g₀ g₁ : ℝ}
    (hlow : 0 < low) (hhigh : 0 < high) (hk : 0 < k)
    (h : min (low * (k * (5 - y) - c) + g₀) (high * (k * (5 - y) - c) + g₁) ≤ z) :
    min (5 - (c + (z - g₀) / low) / k) (5 - (c + (z - g₁) / high) / k) ≤ y := by
  have invert (a g : ℝ) (ha : 0 < a) (h' : a * (k * (5 - y) - c) + g ≤ z) :
      5 - (c + (z - g) / a) / k ≤ y := by
    have hbound : k * (5 - y) - c ≤ (z - g) / a := by
      apply (le_div_iff₀ ha).2
      rw [mul_comm _ a]
      linarith only [h']
    have hdiv : 5 - y ≤ (c + (z - g) / a) / k := by
      apply (le_div_iff₀ hk).2
      rw [mul_comm _ k]
      linarith only [hbound]
    linarith only [hdiv]
  rcases le_total (low * (k * (5 - y) - c) + g₀) (high * (k * (5 - y) - c) + g₁)
    with hl | hh
  · rw [min_eq_left hl] at h
    exact (min_le_left _ _).trans (invert low g₀ hlow h)
  · rw [min_eq_right hh] at h
    exact (min_le_right _ _).trans (invert high g₁ hhigh h)

/-- The sign of the enclosed reach selects the safe vertical slope
when the height inversion is applied to a box of rotations. -/
theorem zero_pitch_reach_in_slope_box {r R k k₀ k₁ : ℝ}
    (hk₀ : 0 < k₀) (hk₁ : k₀ ≤ k) (hk₂ : k ≤ k₁) (hr : r ≤ R) :
    r/k ≤ R/(if 0 ≤ R then k₀ else k₁) := by
  have hk := hk₀.trans_le hk₁
  apply (div_le_div_of_nonneg_right hr hk.le).trans
  split_ifs with hR
  · exact div_le_div_of_nonneg_left hR hk₀ hk₁
  · have hneg : 0 ≤ -R := neg_nonneg.mpr (le_of_not_ge hR)
    have h := div_le_div_of_nonneg_left hneg hk hk₂
    rwa [neg_div, neg_div, neg_le_neg_iff] at h

/-- Substitute the actual lateral equation of a line in the zero-pitch
lower wall and solve for height. -/
theorem zero_pitch_line_floor {u k a x y t z g : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hn : u^2+k^2 = 1)
    (hx : k*x = u*(y-1-t)) (hz : a*(k*(5-y)-u*x)+g ≤ z) :
    5+u^2*(t-4)+k*(g-z)/a ≤ y := by
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [add_mul, div_mul_cancel₀ _ ha.ne']
  have h := mul_le_mul_of_nonneg_right hz hk.le
  have hX := congrArg (fun s : ℝ => a*u*s) hx
  have hN := congrArg (fun s : ℝ => a*(5-y)*s) hn
  nlinarith only [h, hX, hN]

/-- The earlier positive pitch fixes the sign of the height coefficient
when clipping with a second, potentially negative-pitch line. -/
theorem earlier_pitch_line_coefficient {p p₀ κ κ₀ a c : ℝ}
    (hc : c ≠ 0) (hN : κ^2 + p^2 = 1) (hC : c = κ₀*κ + p₀*p)
    (hA : a*c*κ = p₀*κ - κ₀*p) :
    p + a*κ^2 = p₀/c := by
  apply (eq_div_iff hc).2
  have h₁ := congrArg (fun x : ℝ => κ*x) hA
  have h₂ := congrArg (fun x : ℝ => p*x) hC
  have h₃ := congrArg (fun x : ℝ => p₀*x) hN
  nlinarith only [h₁, h₂, h₃]

/-- An earlier slab in the current polar bisector direction has the
same longitudinal coefficient before and after resolving its world rows. -/
theorem earlier_bisector_line_coefficient {u k p t : ℝ}
    (hk : 0 < k) (hn : u^2+k^2+p^2 = 1) :
    u*(u*(t-p/(1+k))) + k*(k*t-p) + p*(1-p^2/(1+k)+t*p) = t := by
  have hden : 1 + k ≠ 0 := by positivity
  have hdiv : (u^2+p^2)/(1+k) = 1-k :=
    (div_eq_iff hden).2 (by nlinarith only [hn])
  calc
    _ = t*(k^2+u^2+p^2)+p*(1-k)-p*((u^2+p^2)/(1+k)) := by ring
    _ = t := by
      rw [show k^2+u^2+p^2 = 1 by nlinarith only [hn], hdiv]
      ring

/-- Counted material in the wings is limited by the available end
intervals and by the bound on the entire occupied section. -/
theorem counted_wing_section {length cap counted available : ℝ}
    (hcap : length ≤ cap) (hpart : counted ≤ length) (hwings : counted ≤ available) :
    length + counted ≤ cap + min cap available :=
  add_le_add hcap (le_min (hpart.trans hcap) hwings)

/-- Both counted sets can be bounded on the same occupied material line. -/
theorem counted_end_and_wing_section {length cap ends wing endsMask wingMask : ℝ}
    (hcap : length ≤ cap) (hends : ends ≤ length) (hwing : wing ≤ length)
    (hem : ends ≤ endsMask) (hwm : wing ≤ wingMask) :
    length + ends + wing ≤ cap + min cap endsMask + min cap wingMask :=
  add_le_add (counted_wing_section hcap hends hem) (le_min (hwing.trans hcap) hwm)

theorem volume_from_end_and_wing {v ends wing clear core cap : ℝ}
    (hclear : v - clear ≤ ends) (hcore : v - core ≤ wing)
    (hcap : v + ends + wing ≤ cap) : v ≤ (cap + clear + core) / 3 := by
  linarith only [hclear, hcore, hcap]

/-- The worst allowed midpoint error over the height gap is controlled
by the gaps at four and five. The bound stays valid for larger gaps. -/
theorem one_wing_common_radius {d h error radius : ℝ}
    (hd : 0 ≤ d) (hh : 0 ≤ h) (he : 0 ≤ error) (he' : error ≤ min (1/2) (h/2))
    (hsmall : radius + d ≤ 1/2)
    (hlarge : radius + Real.sqrt (d^2+1/4) ≤ 7/8) :
    radius + Real.sqrt (d^2+error^2) ≤ 3*(4+h)/8-1 := by
  have he₀ := (le_min_iff.mp he').1
  have he₁ := (le_min_iff.mp he').2
  let s := Real.sqrt (d^2+1/4)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = d^2+1/4 := Real.sq_sqrt (by positivity)
  by_cases h₁ : h ≤ 1
  · have hds : d ≤ s := by nlinarith only [hd, hs, hss]
    have hlin : 0 ≤ (1-h)*d+h*s := by positivity
    have hprod : 0 ≤ 2*h*(1-h)*d*(s-d) := by positivity
    have hidentity : ((1-h)*d+h*s)^2-(d^2+(h/2)^2) = 2*h*(1-h)*d*(s-d) := by
      calc
        _ = 2*h*(1-h)*d*(s-d) + h^2*(s^2-(d^2+1/4)) := by ring
        _ = _ := by rw [hss]; ring
    have heSq : error^2 ≤ (h/2)^2 := by nlinarith only [he, he₁]
    have hsqrt : Real.sqrt (d^2+error^2) ≤ (1-h)*d+h*s := by
      have hexact := Real.sq_sqrt (show 0 ≤ d^2+error^2 by positivity)
      nlinarith only [hexact, Real.sqrt_nonneg (d^2+error^2), hlin, hprod, hidentity, heSq]
    have hbound₀ := mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr h₁)
    have hbound₁ := mul_le_mul_of_nonneg_left hlarge hh
    linarith only [hsqrt, hbound₀, hbound₁]
  · have hsqrt : Real.sqrt (d^2+error^2) ≤ s := by
      apply Real.sqrt_le_sqrt
      nlinarith only [he, he₀]
    linarith only [not_le.mp h₁, hlarge, hsqrt]

theorem one_wing_chord_horizontal_gain {D Y X Z x z U : ℝ}
    (hY : 0 < Y) (hD : 0 ≤ D) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hx' : x ≤ X) (hz' : z ≤ Z) (hU : D+Y ≤ U) (hDsq : D^2 = Y^2+X^2+Z^2) :
    (x^2+z^2)/U ≤ D-Y := by
  have hpos : 0 < U := by linarith only [hY, hD, hU]
  have hdiff : 0 ≤ D-Y := by nlinarith only [hY, hD, hDsq, sq_nonneg X, sq_nonneg Z]
  apply (div_le_iff₀ hpos).2
  have hX : x^2 ≤ X^2 := by nlinarith only [hx, hx']
  have hZ : z^2 ≤ Z^2 := by nlinarith only [hz, hz']
  have hprod := mul_le_mul_of_nonneg_right hU hdiff
  nlinarith only [hX, hZ, hprod, hDsq]

theorem wall_displacement_polygon_margins :
    let x : ℝ := (37*701+710*431)/(655*701+710*619)
    let z : ℝ := (655*x-37)/710
    let d : ℝ := 121/500
    let radius : ℝ := 13/50
    let gain : ℝ := (3/8)*(9/25)^2/(6+25/4)
    9/25 < x ∧
    ((1-4/5)^2+(0-43/100)^2)/4 < d^2 ∧
    ((1-4/5)^2+(309/355-43/100)^2)/4 < d^2 ∧
    ((x-4/5)^2+(z-43/100)^2)/4 < d^2 ∧
    ((431/619-4/5)^2+(0-43/100)^2)/4 < d^2 ∧
    radius < 1/2-d+gain ∧
    d^2+1/4 < (7/8+gain-radius)^2 ∧
    3*(3/20)^2 < radius^2 := by
  norm_num

theorem low_polar_two_wing_span_margin :
    let t : ℝ := (987/1000)*(2118/1000)/2
    let d : ℝ := (987/1000)*(50/11)
    1 < t ∧ t^2 < 2 ∧ t < d ∧ t^2 < (d-t)^2*(t^2-1) := by
  norm_num

theorem next_polar_band_margins :
    4*(7/20 : ℝ) > (1415/1000)*(9/10+(7/20)^2/(19/10)) ∧
    (259/1000 : ℝ)^2 < 19/100-(7/20)^2 ∧
    4*((7/20 : ℝ)+259/1000) > 1+1415/1000 ∧
    (392/1000 : ℝ)^2 < 19/100-(19/100)^2 ∧
    (308/1000 : ℝ)^2 < 19/200 ∧
    (4+(77/475 : ℝ))*(19/100+392/1000) > 1+1415/1000 ∧
    (let t : ℝ := (987/1000)*(2124/1000)/2
     let d : ℝ := (987/1000)*(40/9)
     1 < t ∧ t^2 < 2 ∧ t < d ∧ t^2 < (d-t)^2*(t^2-1)) := by
  norm_num

theorem balanced_polar_chord_cube_margins :
    2*(48/137 : ℝ)^2+(119/137)^2 = 1 ∧
    8*(48/137 : ℝ)-1414214/10^6 > (1+59/100)*(119/137) ∧
    2*(41/400 : ℝ)^2 < (1/2-7/20)^2 ∧
    2*(41/400 : ℝ)^2+1/4 < (7/8-7/20)^2 ∧
    3*(1/5 : ℝ)^2 < (7/20)^2 := by
  norm_num

theorem polar_chord_horizontal_gain_margins :
    (1414214/10^6 : ℝ)+2*(119/137) < (23/5)*2*(48/137) ∧
    (23/5 : ℝ)^2+2 < (19/2-23/5)^2 ∧
    (3/8 : ℝ)*2*(59/100)^2/(19/2) > 1/40 ∧
    3*(43/200 : ℝ)^2 < (3/8)^2 := by
  norm_num

theorem polar_circle_perpendicular_square {u p k x z : ℝ}
    (hn : u^2+p^2+k^2 = 1) :
    x^2+z^2-(u*x+p*z)^2 = k^2*(x^2+z^2)+(p*x-u*z)^2 := by
  have hk : 1-u^2-p^2=k^2 := by linarith only [hn]
  calc
    _ = (1-u^2-p^2)*(x^2+z^2)+(p*x-u*z)^2 := by ring
    _ = _ := by rw [hk]

/-- The two algebraically equal transverse-distance forms used by
`missing_sphere_section` each give a valid upper bound; their minimum is
therefore still an upper bound. The interval layer must prove the three
pointwise enclosure hypotheses supplied here. -/
theorem polar_sphere_miss_square_min_upper {u p k x z upperFirst lowerAlong upperSecond : ℝ}
    (hn : u^2+p^2+k^2 = 1)
    (hfirst : x^2+z^2 ≤ upperFirst)
    (halong : lowerAlong ≤ (u*x+p*z)^2)
    (hsecond : k^2*(x^2+z^2)+(p*x-u*z)^2 ≤ upperSecond) :
    x^2+z^2-(u*x+p*z)^2 ≤ min (upperFirst-lowerAlong) upperSecond := by
  have hfirst_bound := sub_le_sub hfirst halong
  have hsecond_eq := polar_circle_perpendicular_square (u := u) (p := p) (k := k)
    (x := x) (z := z) hn
  have hsecond_bound : x^2+z^2-(u*x+p*z)^2 ≤ upperSecond := by
    rw [hsecond_eq]
    exact hsecond
  exact le_min hfirst_bound hsecond_bound

/-- Integer square-root radicands in `placed_wall_sphere` stay below the
31-bit exactness threshold when the witness offsets have their geometric
unit-width and six-unit-height bounds. -/
theorem polar_placed_wall_sqrt_inputs_safe (dx dz dy span : ℤ)
    (hdxLo : -1000000 ≤ dx) (hdxHi : dx ≤ 1000000)
    (hdzLo : -1000000 ≤ dz) (hdzHi : dz ≤ 1000000)
    (hdyLo : 0 ≤ dy) (hdyHi : dy ≤ 1000000)
    (hspanLo : 0 ≤ span) (hspanHi : span ≤ 6000000) :
    dx^2+dz^2 < 2^62 ∧
    dx^2+dz^2+1000000^2/4 < 2^62 ∧
    dx^2+dz^2+dy^2 < 2^62 ∧
    span^2+2*1000000^2 < 2^62 := by
  have hdxSq : dx^2 ≤ 1000000^2 := by
    have hplus : 0 ≤ (1000000:ℤ)+dx := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hdxHi) hplus]
  have hdzSq : dz^2 ≤ 1000000^2 := by
    have hplus : 0 ≤ (1000000:ℤ)+dz := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hdzHi) hplus]
  have hdySq : dy^2 ≤ 1000000^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdyHi) (add_nonneg hdyLo (by norm_num : 0 ≤ (1000000:ℤ)))]
  have hspanSq : span^2 ≤ 6000000^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hspanHi) (add_nonneg hspanLo (by norm_num : 0 ≤ (6000000:ℤ)))]
  constructor
  · nlinarith [hdxSq, hdzSq]
  constructor
  · norm_num at *; nlinarith [hdxSq, hdzSq]
  constructor
  · nlinarith [hdxSq, hdzSq, hdySq]
  · norm_num at *; nlinarith [hspanSq]

/- The C++ directed rounding operations are declared here because the placed
witness coordinate helpers below use them. -/
def polarCxxDown (numerator denominator : ℤ) : ℤ :=
  numerator.tdiv denominator -
    if numerator.tmod denominator < 0 then 1 else 0

def polarCxxUp (numerator denominator : ℤ) : ℤ :=
  numerator.tdiv denominator +
    if numerator.tmod denominator > 0 then 1 else 0

def polarCxxMulLower (aLo aHi bLo bHi : ℤ) : ℤ :=
  polarCxxDown (min (min (aLo*bLo) (aLo*bHi)) (min (aHi*bLo) (aHi*bHi))) 1000000

def polarCxxMulUpper (aLo aHi bLo bHi : ℤ) : ℤ :=
  polarCxxUp (max (max (aLo*bLo) (aLo*bHi)) (max (aHi*bLo) (aHi*bHi))) 1000000

def polarCxxDivLower (aLo aHi bLo bHi : ℤ) : ℤ :=
  polarCxxMulLower aLo aHi (polarCxxDown (1000000*1000000) bHi)
    (polarCxxUp (1000000*1000000) bLo)

def polarCxxDivUpper (aLo aHi bLo bHi : ℤ) : ℤ :=
  polarCxxMulUpper aLo aHi (polarCxxDown (1000000*1000000) bHi)
    (polarCxxUp (1000000*1000000) bLo)

/-- Integer endpoint interval used to state the range invariant of the
successful coordinate intersections in `tighten_wall_coordinate`. -/
structure PolarCxxInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def polarCxxContains (interval : PolarCxxInterval) (value : ℝ) : Prop :=
  (interval.lo : ℝ)/1000000 ≤ value ∧
    value ≤ (interval.hi : ℝ)/1000000

theorem polarCxxContains_congr
    {interval : PolarCxxInterval} {x y : ℝ} (hxy : x=y)
    (h : polarCxxContains interval x) : polarCxxContains interval y := by
  rw [hxy] at h
  exact h

theorem polarCxxContains_interval_valid
    (interval : PolarCxxInterval) (value : ℝ)
    (hcontains : polarCxxContains interval value) : interval.lo ≤ interval.hi := by
  have hreal := hcontains.1.trans hcontains.2
  have hscaled : (interval.lo : ℝ) ≤ interval.hi :=
    (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1000000)).mp hreal
  exact_mod_cast hscaled

def polarCxxIntervalNeg (a : PolarCxxInterval) : PolarCxxInterval :=
  ⟨-a.hi,-a.lo⟩

def polarCxxIntervalAdd (a b : PolarCxxInterval) : PolarCxxInterval :=
  ⟨a.lo+b.lo,a.hi+b.hi⟩

def polarCxxIntervalSub (a b : PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalAdd a (polarCxxIntervalNeg b)

def polarCxxRestrictPositive
    (coordinate value : PolarCxxInterval) (weight : ℤ) : PolarCxxInterval :=
  ⟨max coordinate.lo (polarCxxDown (value.lo*1000000) weight),
    min coordinate.hi (polarCxxUp (value.hi*1000000) weight)⟩

/-- Exact scaled-integer state update performed by the C++ `restrict_coordinate`
helper for a scalar weight and an outward rest/range interval. -/
def polarCxxRestrictCoordinate
    (coordinate rest range : PolarCxxInterval) (weight : ℤ) : PolarCxxInterval :=
  if weight = 0 then coordinate else
    let rawValue := polarCxxIntervalSub range rest
    if weight < 0 then
      polarCxxRestrictPositive coordinate (polarCxxIntervalNeg rawValue) (-weight)
    else polarCxxRestrictPositive coordinate rawValue weight

def polarCxxIntervalMul (a b : PolarCxxInterval) : PolarCxxInterval :=
  ⟨polarCxxMulLower a.lo a.hi b.lo b.hi,
    polarCxxMulUpper a.lo a.hi b.lo b.hi⟩

def polarCxxIntervalDiv (a b : PolarCxxInterval) : PolarCxxInterval :=
  ⟨polarCxxDivLower a.lo a.hi b.lo b.hi,
    polarCxxDivUpper a.lo a.hi b.lo b.hi⟩

/-- The componentwise interval hull used by the C++ `support` loop when it
collects the projection intervals of the four rectangle vertices. -/
def polarCxxIntervalHull (a b : PolarCxxInterval) : PolarCxxInterval :=
  ⟨min a.lo b.lo,max a.hi b.hi⟩

def polarCxxIntervalHullFrom (initial : PolarCxxInterval) :
    List PolarCxxInterval → PolarCxxInterval
  | [] => initial
  | next::rest => polarCxxIntervalHullFrom (polarCxxIntervalHull initial next) rest

def polarCxxSupportVertexProjection (a b : PolarCxxInterval)
    (vertex : PolarCxxInterval × PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalAdd (polarCxxIntervalMul a vertex.1)
    (polarCxxIntervalMul b vertex.2)

/-- Hull of the four projection intervals accumulated by the C++ support loop. -/
def polarCxxSupportVerticesHull4 (a b : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalHull
    (polarCxxIntervalHull (polarCxxSupportVertexProjection a b v00)
      (polarCxxSupportVertexProjection a b v01))
    (polarCxxIntervalHull (polarCxxSupportVertexProjection a b v10)
      (polarCxxSupportVertexProjection a b v11))

/-- The canonical four-way interval hull equals the C++ loop that initializes
from vertex zero and folds all four vertex projections in array order. -/
theorem polarCxxSupportVerticesHull4_matches_source_fold
    (a b : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval) :
    polarCxxSupportVerticesHull4 a b v00 v01 v10 v11 =
      polarCxxIntervalHullFrom (polarCxxSupportVertexProjection a b v00)
        [polarCxxSupportVertexProjection a b v00,
         polarCxxSupportVertexProjection a b v01,
         polarCxxSupportVertexProjection a b v10,
         polarCxxSupportVertexProjection a b v11] := by
  cases a with
  | mk aLo aHi =>
    cases b with
    | mk bLo bHi =>
      cases v00 with
      | mk v00x v00y =>
        cases v01 with
        | mk v01x v01y =>
          cases v10 with
          | mk v10x v10y =>
            cases v11 with
            | mk v11x v11y =>
              simp [polarCxxSupportVerticesHull4,polarCxxIntervalHullFrom,
                polarCxxIntervalHull,polarCxxSupportVertexProjection,
                min_assoc,max_assoc]

/-- The hull is unchanged when the two coordinate endpoint pairs in each
rectangle row are swapped. This accounts for the C++ floor-vertex traversal
order when the rectangle axes are exchanged in the contact map. -/
theorem polarCxxSupportVerticesHull4_swap_pairs
    (a b : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval) :
    polarCxxSupportVerticesHull4 a b v01 v00 v11 v10 =
      polarCxxSupportVerticesHull4 a b v00 v01 v10 v11 := by
  cases a with
  | mk aLo aHi =>
    cases b with
    | mk bLo bHi =>
      cases v00 with
      | mk v00x v00y =>
        cases v01 with
        | mk v01x v01y =>
          cases v10 with
          | mk v10x v10y =>
            cases v11 with
            | mk v11x v11y =>
              simp [polarCxxSupportVerticesHull4,polarCxxIntervalHull,
                polarCxxSupportVertexProjection,min_comm,max_comm]

/-- Outward-free endpoint intersection: exactly the `max`/`min` assignment
performed by `tighten_wall_coordinate` after a positive-coefficient clip. -/
def polarCxxIntersect (current candidate : PolarCxxInterval) : PolarCxxInterval :=
  ⟨max current.lo candidate.lo, min current.hi candidate.hi⟩

def polarCxxUnitComplement (interval : PolarCxxInterval) : PolarCxxInterval :=
  ⟨1000000-interval.hi,1000000-interval.lo⟩

def polarCxxClip (current candidate : PolarCxxInterval) : Option PolarCxxInterval :=
  let narrowed := polarCxxIntersect current candidate
  if narrowed.lo ≤ narrowed.hi then some narrowed else none

def polarCxxNormalizeConstraint (coefficient rest required : PolarCxxInterval) :
    PolarCxxInterval × PolarCxxInterval × PolarCxxInterval :=
  if coefficient.hi < 0 then
    (polarCxxIntervalNeg coefficient,polarCxxIntervalNeg rest,
      polarCxxIntervalNeg required)
  else (coefficient,rest,required)

def polarCxxNormalizeReal (coefficient : PolarCxxInterval) (value : ℝ) : ℝ :=
  if coefficient.hi < 0 then -value else value

/-- Interval-state model of `tighten_wall_coordinate`: reject a disjoint
image; normalize a negative coefficient; when the normalized coefficient is
strictly positive, intersect with `(required-rest)/coefficient`; otherwise
leave the coordinate unchanged. -/
def polarCxxTightenCoordinate (coordinate coefficient rest required : PolarCxxInterval) :
    Option PolarCxxInterval :=
  let image := polarCxxIntervalAdd (polarCxxIntervalMul coefficient coordinate) rest
  if image.hi < required.lo ∨ image.lo > required.hi then none else
    let normalized := polarCxxNormalizeConstraint coefficient rest required
    if normalized.1.lo > 0 then
      let allowed := polarCxxIntervalDiv
        (polarCxxIntervalSub normalized.2.2 normalized.2.1) normalized.1
      polarCxxClip coordinate allowed
    else if coordinate.lo ≤ coordinate.hi then some coordinate else none

structure PolarCxxWitnessState where
  lowerHeight : PolarCxxInterval
  lowerZ : PolarCxxInterval
  upperHeight : PolarCxxInterval
  upperX : PolarCxxInterval

structure PolarCxxPlacementBox where
  crossing : PolarCxxInterval
  level : PolarCxxInterval

structure PolarCxxPlacementStrip where
  crossingWeight : PolarCxxInterval
  levelWeight : PolarCxxInterval
  range : PolarCxxInterval

structure PolarCxxPlacementSupport where
  weight : ℤ
  lo : ℤ
  hi : ℤ

def polarCxxPlacementSupportPointwise
    (crossing level : ℝ) (support : PolarCxxPlacementSupport) : Prop :=
  0 < support.weight ∧
    (support.lo:ℝ)/1000000 ≤ crossing+(support.weight:ℝ)/2*level ∧
    crossing+(support.weight:ℝ)/2*level ≤ (support.hi:ℝ)/1000000

def polarCxxPlacementStripPointwise
    (crossing level : ℝ) (strip : PolarCxxPlacementStrip) : Prop :=
  strip.crossingWeight.hi=strip.crossingWeight.lo ∧
    strip.levelWeight.hi=strip.levelWeight.lo ∧
    polarCxxContains strip.range
      ((strip.crossingWeight.lo:ℝ)/1000000*crossing+
        (strip.levelWeight.lo:ℝ)/1000000*level)

def polarCxxRestrictPlacementStrip
    (box : PolarCxxPlacementBox) (strip : PolarCxxPlacementStrip) :
    PolarCxxPlacementBox :=
  let crossing := polarCxxRestrictCoordinate box.crossing
    (polarCxxIntervalMul strip.levelWeight box.level)
    strip.range strip.crossingWeight.lo
  let level := polarCxxRestrictCoordinate box.level
    (polarCxxIntervalMul strip.crossingWeight crossing)
    strip.range strip.levelWeight.lo
  ⟨crossing,level⟩

def polarCxxRestrictPlacementSupport
    (box : PolarCxxPlacementBox) (weight supportLo supportHi : ℤ) : PolarCxxPlacementBox :=
  let crossingLo := max box.crossing.lo
    (polarCxxDown (2*supportLo-weight*box.level.hi) 2)
  let levelLo := max box.level.lo
    (polarCxxDown (2*supportLo-2*box.crossing.hi) weight)
  let crossingHi := min box.crossing.hi
    (polarCxxUp (2*supportHi-weight*box.level.lo) 2)
  let levelHi := min box.level.hi
    (polarCxxUp (2*supportHi-2*box.crossing.lo) weight)
  ⟨⟨crossingLo,crossingHi⟩,⟨levelLo,levelHi⟩⟩

def polarCxxApplyPlacementSupports (box : PolarCxxPlacementBox) :
    List PolarCxxPlacementSupport → PolarCxxPlacementBox
  | [] => box
  | support :: rest =>
      polarCxxApplyPlacementSupports
        (polarCxxRestrictPlacementSupport box support.weight support.lo support.hi) rest

def polarCxxApplyPlacementStrips (box : PolarCxxPlacementBox) :
    List PolarCxxPlacementStrip → PolarCxxPlacementBox
  | [] => box
  | strip :: rest =>
      polarCxxApplyPlacementStrips (polarCxxRestrictPlacementStrip box strip) rest

def polarCxxApplyPlacementPruning
    (box : PolarCxxPlacementBox) (supports : List PolarCxxPlacementSupport)
    (strips : List PolarCxxPlacementStrip) : PolarCxxPlacementBox :=
  polarCxxApplyPlacementStrips (polarCxxApplyPlacementSupports box supports) strips

structure PolarCxxWitnessRow where
  x : PolarCxxInterval
  y : PolarCxxInterval
  z : PolarCxxInterval

structure PolarCxxRealRow where
  x : ℝ
  y : ℝ
  z : ℝ

@[ext]
theorem polarCxxRealRow_ext {a b : PolarCxxRealRow}
    (hx : a.x=b.x) (hy : a.y=b.y) (hz : a.z=b.z) : a=b := by
  cases a
  cases b
  simp_all

structure PolarCxxExactWitnessRow where
  x : ℝ
  y : ℝ
  z : ℝ
  lowerComponent : ℝ
  upperComponent : ℝ

def polarCxxExactWitnessRowsWithContacts
    (rows : PolarCxxRealRow × PolarCxxRealRow)
    (lower0 upper0 lower1 upper1 : ℝ) :
    PolarCxxExactWitnessRow × PolarCxxExactWitnessRow :=
  (⟨rows.1.x,rows.1.y,rows.1.z,lower0,upper0⟩,
   ⟨rows.2.x,rows.2.y,rows.2.z,lower1,upper1⟩)

structure PolarCxxExactWitnessContact
    (row : PolarCxxExactWitnessRow)
    (xAtThree zAtThree lowerHeight lowerZ upperHeight upperX : ℝ) : Prop where
  lowerComponentLo : -1/2 ≤ row.lowerComponent
  lowerComponentHi : row.lowerComponent ≤ 1/2
  upperComponentLo : -1/2 ≤ row.upperComponent
  upperComponentHi : row.upperComponent ≤ 1/2
  lowerEquation : row.y*lowerHeight+
    (-(row.x*xAtThree+row.z*zAtThree))+row.z*lowerZ=row.lowerComponent
  upperEquation : row.y*upperHeight+
    (-(row.x*xAtThree+row.z*zAtThree))+row.z+row.x*upperX=row.upperComponent

def polarCxxWitnessHalfUnit : PolarCxxInterval := ⟨-500000,500000⟩
def polarCxxWitnessFullUnit : PolarCxxInterval := ⟨-1000000,1000000⟩
def polarCxxWitnessUnit : PolarCxxInterval := ⟨0,1000000⟩

def polarCxxWitnessInitial : PolarCxxWitnessState :=
  ⟨⟨-3000000,-2000000⟩,polarCxxWitnessUnit,
    ⟨2000000,3000000⟩,polarCxxWitnessUnit⟩

structure PolarCxxWitnessRanges (state : PolarCxxWitnessState) : Prop where
  lowerHeightLo : -3000000 ≤ state.lowerHeight.lo
  lowerHeightOrd : state.lowerHeight.lo ≤ state.lowerHeight.hi
  lowerHeightHi : state.lowerHeight.hi ≤ -2000000
  lowerZLo : 0 ≤ state.lowerZ.lo
  lowerZOrd : state.lowerZ.lo ≤ state.lowerZ.hi
  lowerZHi : state.lowerZ.hi ≤ 1000000
  upperHeightLo : 2000000 ≤ state.upperHeight.lo
  upperHeightOrd : state.upperHeight.lo ≤ state.upperHeight.hi
  upperHeightHi : state.upperHeight.hi ≤ 3000000
  upperXLo : 0 ≤ state.upperX.lo
  upperXOrd : state.upperX.lo ≤ state.upperX.hi
  upperXHi : state.upperX.hi ≤ 1000000

def polarCxxWitnessOffset (row : PolarCxxWitnessRow)
    (xAtThree zAtThree : PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalSub
    (polarCxxIntervalNeg (polarCxxIntervalMul row.x xAtThree))
    (polarCxxIntervalMul row.z zAtThree)

/-- One successful row iteration of `placed_wall_sphere`. Its existential
intermediates follow the exact C++ update order, including the reflected
`dz = one - lower_z` clip and reflection back to `lower_z`. -/
def polarCxxPlacedWitnessSweep
    (state : PolarCxxWitnessState) (row : PolarCxxWitnessRow)
    (xAtThree zAtThree : PolarCxxInterval) (output : PolarCxxWitnessState) : Prop :=
  ∃ lowerHeight lowerZ upperHeight upperX upperX' dz' : PolarCxxInterval,
    polarCxxTightenCoordinate state.lowerHeight row.y
      (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree)
        (polarCxxIntervalMul row.z state.lowerZ)) polarCxxWitnessHalfUnit =
      some lowerHeight ∧
    polarCxxTightenCoordinate state.lowerZ row.z
      (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree)
        (polarCxxIntervalMul row.y lowerHeight)) polarCxxWitnessHalfUnit =
      some lowerZ ∧
    polarCxxTightenCoordinate state.upperHeight row.y
      (polarCxxIntervalAdd
        (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree) row.z)
        (polarCxxIntervalMul row.x state.upperX)) polarCxxWitnessHalfUnit =
      some upperHeight ∧
    polarCxxTightenCoordinate state.upperX row.x
      (polarCxxIntervalAdd
        (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree) row.z)
        (polarCxxIntervalMul row.y upperHeight)) polarCxxWitnessHalfUnit =
      some upperX ∧
    polarCxxTightenCoordinate upperX row.x
      (polarCxxIntervalAdd
        (polarCxxIntervalMul row.y
          (polarCxxIntervalSub upperHeight lowerHeight))
        (polarCxxIntervalMul row.z (polarCxxUnitComplement lowerZ)))
      polarCxxWitnessFullUnit = some upperX' ∧
    polarCxxTightenCoordinate (polarCxxUnitComplement lowerZ) row.z
      (polarCxxIntervalAdd
        (polarCxxIntervalMul row.y
          (polarCxxIntervalSub upperHeight lowerHeight))
        (polarCxxIntervalMul row.x upperX'))
      polarCxxWitnessFullUnit = some dz' ∧
    output = ⟨lowerHeight,polarCxxUnitComplement dz',upperHeight,upperX'⟩

def polarCxxPlacedWitnessPass
    (row0 row1 : PolarCxxWitnessRow) (xAtThree zAtThree : PolarCxxInterval)
    (output : PolarCxxWitnessState) : Prop :=
  ∃ state1 state2 state3 : PolarCxxWitnessState,
    polarCxxPlacedWitnessSweep polarCxxWitnessInitial row0 xAtThree zAtThree state1 ∧
    polarCxxPlacedWitnessSweep state1 row1 xAtThree zAtThree state2 ∧
    polarCxxPlacedWitnessSweep state2 row0 xAtThree zAtThree state3 ∧
    polarCxxPlacedWitnessSweep state3 row1 xAtThree zAtThree output

/-- A nonempty C++ coordinate intersection cannot escape its previous
interval, even when the newly isolated constraint is arbitrary. -/
theorem polar_cxx_intersection_refines
    (base current candidate : PolarCxxInterval)
    (hcurrentLo : base.lo ≤ current.lo) (hcurrentHi : current.hi ≤ base.hi)
    (hvalid : (polarCxxIntersect current candidate).lo ≤
      (polarCxxIntersect current candidate).hi) :
    base.lo ≤ (polarCxxIntersect current candidate).lo ∧
      (polarCxxIntersect current candidate).lo ≤ base.hi ∧
      base.lo ≤ (polarCxxIntersect current candidate).hi ∧
      (polarCxxIntersect current candidate).hi ≤ base.hi := by
  change max current.lo candidate.lo ≤ min current.hi candidate.hi at hvalid
  simp only [polarCxxIntersect]
  exact ⟨le_trans hcurrentLo (le_max_left _ _),
    le_trans hvalid (le_trans (min_le_left _ _) hcurrentHi),
    le_trans hcurrentLo (le_trans (le_max_left _ _) hvalid),
    le_trans (min_le_left _ _) hcurrentHi⟩

theorem polar_cxx_clip_refines
    (base current candidate : PolarCxxInterval)
    (hcurrentLo : base.lo ≤ current.lo) (hcurrentHi : current.hi ≤ base.hi)
    (result : PolarCxxInterval)
    (hclip : polarCxxClip current candidate = some result) :
    base.lo ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ base.hi := by
  by_cases hvalid : (polarCxxIntersect current candidate).lo ≤
      (polarCxxIntersect current candidate).hi
  · simp [polarCxxClip,hvalid] at hclip
    cases hclip
    have h := polar_cxx_intersection_refines base current candidate
      hcurrentLo hcurrentHi hvalid
    exact ⟨h.1,hvalid,h.2.2.2⟩
  · simp [polarCxxClip,hvalid] at hclip

theorem polarCxxIntersect_contains
    (current candidate : PolarCxxInterval) (value : ℝ)
    (hcurrent : polarCxxContains current value)
    (hcandidate : polarCxxContains candidate value) :
    polarCxxContains (polarCxxIntersect current candidate) value := by
  have hscale : (0:ℝ) < 1000000 := by norm_num
  have hcurrentLo := (div_le_iff₀ hscale).mp hcurrent.1
  have hcandidateLo := (div_le_iff₀ hscale).mp hcandidate.1
  have hcurrentHi := (le_div_iff₀ hscale).mp hcurrent.2
  have hcandidateHi := (le_div_iff₀ hscale).mp hcandidate.2
  constructor
  · change ((max current.lo candidate.lo : ℤ) : ℝ)/1000000 ≤ value
    rw [Int.cast_max]
    exact (div_le_iff₀ hscale).2 (max_le hcurrentLo hcandidateLo)
  · change value ≤ ((min current.hi candidate.hi : ℤ) : ℝ)/1000000
    rw [Int.cast_min]
    exact (le_div_iff₀ hscale).2 (le_min hcurrentHi hcandidateHi)

/-- A successful `tighten_wall_coordinate` update cannot escape the previous
coordinate range. Its coefficient/rest/required interval formulas are the
same fixed-scale operations used by the C++ verifier. -/
theorem polar_cxx_tighten_coordinate_refines
    (base coordinate coefficient rest required result : PolarCxxInterval)
    (hcoordinateLo : base.lo ≤ coordinate.lo)
    (hcoordinateOrd : coordinate.lo ≤ coordinate.hi)
    (hcoordinateHi : coordinate.hi ≤ base.hi)
    (hupdate : polarCxxTightenCoordinate coordinate coefficient rest required =
      some result) :
    base.lo ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ base.hi := by
  let image := polarCxxIntervalAdd (polarCxxIntervalMul coefficient coordinate) rest
  let normalized := polarCxxNormalizeConstraint coefficient rest required
  by_cases hdisjoint : image.hi < required.lo ∨ image.lo > required.hi
  · simp [polarCxxTightenCoordinate,image,hdisjoint] at hupdate
  · by_cases hpositive : normalized.1.lo > 0
    · let allowed := polarCxxIntervalDiv
        (polarCxxIntervalSub normalized.2.2 normalized.2.1) normalized.1
      have hclip : polarCxxClip coordinate allowed = some result := by
        simpa [polarCxxTightenCoordinate,image,normalized,hdisjoint,hpositive,allowed]
          using hupdate
      exact polar_cxx_clip_refines base coordinate allowed
        hcoordinateLo hcoordinateHi result hclip
    · have hsame : result = coordinate := by
        simp [polarCxxTightenCoordinate,image,normalized,hdisjoint,hpositive,
          hcoordinateOrd] at hupdate
        exact hupdate.symm
      subst result
      exact ⟨hcoordinateLo,hcoordinateOrd,hcoordinateHi⟩

/-- A successful finite chain of C++ endpoint intersections remains inside
the interval supplied before the first clip. -/
def polarCxxIntersectAll (current : PolarCxxInterval) :
    List PolarCxxInterval → Option PolarCxxInterval
  | [] => some current
  | candidate :: rest =>
      let narrowed := polarCxxIntersect current candidate
      if narrowed.lo ≤ narrowed.hi then polarCxxIntersectAll narrowed rest else none

theorem polar_cxx_intersection_chain_refines
    (base current : PolarCxxInterval) (candidates : List PolarCxxInterval)
    (result : PolarCxxInterval)
    (hcurrentLo : base.lo ≤ current.lo) (hcurrentOrd : current.lo ≤ current.hi)
    (hcurrentHi : current.hi ≤ base.hi)
    (hchain : polarCxxIntersectAll current candidates = some result) :
    base.lo ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ base.hi := by
  induction candidates generalizing current result with
  | nil =>
      simp [polarCxxIntersectAll] at hchain
      cases hchain
      exact ⟨hcurrentLo,hcurrentOrd,hcurrentHi⟩
  | cons candidate rest ih =>
      simp only [polarCxxIntersectAll] at hchain
      by_cases hvalid :
          (polarCxxIntersect current candidate).lo ≤
            (polarCxxIntersect current candidate).hi
      · simp [hvalid] at hchain
        have hstep := polar_cxx_intersection_refines base current candidate
          hcurrentLo hcurrentHi hvalid
        exact ih (polarCxxIntersect current candidate) result
          hstep.1 hvalid hstep.2.2.2 hchain
      · simp [hvalid] at hchain

/-- Any number of successful clips of the complementary lower-wall z
coordinate still lies in the original unit interval. -/
theorem polar_cxx_unit_intersection_chain_preserves
    (current : PolarCxxInterval) (candidates : List PolarCxxInterval)
    (result : PolarCxxInterval)
    (hlo : 0 ≤ current.lo) (hord : current.lo ≤ current.hi)
    (hhi : current.hi ≤ 1000000)
    (hchain : polarCxxIntersectAll current candidates = some result) :
    0 ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ 1000000 := by
  exact polar_cxx_intersection_chain_refines ⟨0,1000000⟩ current candidates result
    hlo hord hhi hchain

theorem polar_cxx_unit_complement_preserves
    (interval : PolarCxxInterval)
    (hlo : 0 ≤ interval.lo) (_hord : interval.lo ≤ interval.hi)
    (hhi : interval.hi ≤ 1000000) :
    0 ≤ (polarCxxUnitComplement interval).lo ∧
      (polarCxxUnitComplement interval).lo ≤
        (polarCxxUnitComplement interval).hi ∧
      (polarCxxUnitComplement interval).hi ≤ 1000000 := by
  simp only [polarCxxUnitComplement]
  omega

theorem polar_cxx_witness_initial_ranges :
    PolarCxxWitnessRanges polarCxxWitnessInitial := by
  constructor <;> norm_num [PolarCxxWitnessRanges,polarCxxWitnessInitial,
    polarCxxWitnessUnit]

/-- Each successful row iteration in the two-sweep witness tightening keeps
all four interval states inside their initialized geometric ranges. -/
theorem polar_cxx_placed_witness_sweep_preserves_ranges
    (state : PolarCxxWitnessState) (row : PolarCxxWitnessRow)
    (xAtThree zAtThree : PolarCxxInterval) (output : PolarCxxWitnessState)
    (hranges : PolarCxxWitnessRanges state)
    (hsweep : polarCxxPlacedWitnessSweep state row xAtThree zAtThree output) :
    PolarCxxWitnessRanges output := by
  rcases hsweep with
    ⟨lowerHeight,lowerZ,upperHeight,upperX,upperX',dz',
      hLower,hZ,hUpper,hX,hX',hDz,hOutput⟩
  have hLowerRange := polar_cxx_tighten_coordinate_refines
    ⟨-3000000,-2000000⟩ state.lowerHeight row.y
    (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree)
      (polarCxxIntervalMul row.z state.lowerZ)) polarCxxWitnessHalfUnit lowerHeight
    hranges.lowerHeightLo hranges.lowerHeightOrd hranges.lowerHeightHi hLower
  have hLowerZRange := polar_cxx_tighten_coordinate_refines
    polarCxxWitnessUnit state.lowerZ row.z
    (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree)
      (polarCxxIntervalMul row.y lowerHeight)) polarCxxWitnessHalfUnit lowerZ
    hranges.lowerZLo hranges.lowerZOrd hranges.lowerZHi hZ
  have hUpperRange := polar_cxx_tighten_coordinate_refines
    ⟨2000000,3000000⟩ state.upperHeight row.y
    (polarCxxIntervalAdd
      (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree) row.z)
      (polarCxxIntervalMul row.x state.upperX)) polarCxxWitnessHalfUnit upperHeight
    hranges.upperHeightLo hranges.upperHeightOrd hranges.upperHeightHi hUpper
  have hUpperXRange := polar_cxx_tighten_coordinate_refines
    polarCxxWitnessUnit state.upperX row.x
    (polarCxxIntervalAdd
      (polarCxxIntervalAdd (polarCxxWitnessOffset row xAtThree zAtThree) row.z)
      (polarCxxIntervalMul row.y upperHeight)) polarCxxWitnessHalfUnit upperX
    hranges.upperXLo hranges.upperXOrd hranges.upperXHi hX
  have hUpperXSecondRange := polar_cxx_tighten_coordinate_refines
    polarCxxWitnessUnit upperX row.x
    (polarCxxIntervalAdd
      (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight lowerHeight))
      (polarCxxIntervalMul row.z (polarCxxUnitComplement lowerZ)))
    polarCxxWitnessFullUnit upperX' hUpperXRange.1 hUpperXRange.2.1
    hUpperXRange.2.2 hX'
  have hDzInitial := polar_cxx_unit_complement_preserves lowerZ
    hLowerZRange.1 hLowerZRange.2.1 hLowerZRange.2.2
  have hDzRange := polar_cxx_tighten_coordinate_refines
    polarCxxWitnessUnit (polarCxxUnitComplement lowerZ) row.z
    (polarCxxIntervalAdd
      (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight lowerHeight))
      (polarCxxIntervalMul row.x upperX'))
    polarCxxWitnessFullUnit dz' hDzInitial.1 hDzInitial.2.1 hDzInitial.2.2 hDz
  have hLowerZOutput := polar_cxx_unit_complement_preserves dz'
    hDzRange.1 hDzRange.2.1 hDzRange.2.2
  cases hOutput
  exact ⟨hLowerRange.1,hLowerRange.2.1,hLowerRange.2.2,
    hLowerZOutput.1,hLowerZOutput.2.1,hLowerZOutput.2.2,
    hUpperRange.1,hUpperRange.2.1,hUpperRange.2.2,
    hUpperXSecondRange.1,hUpperXSecondRange.2.1,hUpperXSecondRange.2.2⟩

theorem polar_cxx_placed_witness_pass_preserves_ranges
    (row0 row1 : PolarCxxWitnessRow) (xAtThree zAtThree : PolarCxxInterval)
    (output : PolarCxxWitnessState)
    (hpass : polarCxxPlacedWitnessPass row0 row1 xAtThree zAtThree output) :
    PolarCxxWitnessRanges output := by
  rcases hpass with ⟨state1,state2,state3,h1,h2,h3,h4⟩
  have hstate1 := polar_cxx_placed_witness_sweep_preserves_ranges
    polarCxxWitnessInitial row0 xAtThree zAtThree state1
    polar_cxx_witness_initial_ranges h1
  have hstate2 := polar_cxx_placed_witness_sweep_preserves_ranges
    state1 row1 xAtThree zAtThree state2 hstate1 h2
  have hstate3 := polar_cxx_placed_witness_sweep_preserves_ranges
    state2 row0 xAtThree zAtThree state3 hstate2 h3
  exact polar_cxx_placed_witness_sweep_preserves_ranges
    state3 row1 xAtThree zAtThree output hstate3 h4

theorem polar_cxx_unit_intersection_preserves
    (current candidate : PolarCxxInterval)
    (hlo : 0 ≤ current.lo)
    (hhi : current.hi ≤ 1000000)
    (hvalid : (polarCxxIntersect current candidate).lo ≤
      (polarCxxIntersect current candidate).hi) :
    0 ≤ (polarCxxIntersect current candidate).lo ∧
      (polarCxxIntersect current candidate).lo ≤
        (polarCxxIntersect current candidate).hi ∧
      (polarCxxIntersect current candidate).hi ≤ 1000000 := by
  have h := polar_cxx_intersection_refines
    ⟨0,1000000⟩ current candidate hlo hhi hvalid
  exact ⟨h.1,hvalid,h.2.2.2⟩

/-- The two kinds of successful unit-coordinate updates in
`placed_wall_sphere`: direct tightening and tightening the reflected `dz`
interval before reflecting it back to `lower_z`. -/
inductive PolarCxxUnitUpdate where
  | keep
  | tighten (coefficient rest required : PolarCxxInterval)
  | complementTighten (coefficient rest required : PolarCxxInterval)
  deriving DecidableEq, Repr

def polarCxxUnitUpdatePointwise (value : ℝ) : PolarCxxUnitUpdate → Prop
  | .keep => True
  | .tighten coefficient rest required =>
      ∃ c r q : ℝ, polarCxxContains coefficient c ∧
        polarCxxContains rest r ∧ polarCxxContains required q ∧ c*value+r=q
  | .complementTighten coefficient rest required =>
      ∃ c r q : ℝ, polarCxxContains coefficient c ∧
        polarCxxContains rest r ∧ polarCxxContains required q ∧ c*(1-value)+r=q

def polarCxxApplyUnitUpdate (current : PolarCxxInterval) :
    PolarCxxUnitUpdate → Option PolarCxxInterval
  | .keep => some current
  | .tighten coefficient rest required =>
      polarCxxTightenCoordinate current coefficient rest required
  | .complementTighten coefficient rest required =>
      match polarCxxTightenCoordinate (polarCxxUnitComplement current)
          coefficient rest required with
      | none => none
      | some narrowed => some (polarCxxUnitComplement narrowed)

theorem polar_cxx_unit_update_preserves
    (current : PolarCxxInterval) (update : PolarCxxUnitUpdate)
    (result : PolarCxxInterval)
    (hcurrent : 0 ≤ current.lo ∧ current.lo ≤ current.hi ∧
      current.hi ≤ 1000000)
    (hupdate : polarCxxApplyUnitUpdate current update = some result) :
    0 ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ 1000000 := by
  cases update with
  | keep =>
      simp [polarCxxApplyUnitUpdate] at hupdate
      cases hupdate
      exact hcurrent
  | tighten coefficient rest required =>
      simp only [polarCxxApplyUnitUpdate] at hupdate
      exact polar_cxx_tighten_coordinate_refines ⟨0,1000000⟩ current
        coefficient rest required result hcurrent.1 hcurrent.2.1 hcurrent.2.2 hupdate
  | complementTighten coefficient rest required =>
      have hreflect := polar_cxx_unit_complement_preserves current
        hcurrent.1 hcurrent.2.1 hcurrent.2.2
      simp only [polarCxxApplyUnitUpdate] at hupdate
      cases hstep : polarCxxTightenCoordinate (polarCxxUnitComplement current)
          coefficient rest required with
      | none => simp [hstep] at hupdate
      | some narrowed =>
          simp [hstep] at hupdate
          have hmiddle := polar_cxx_tighten_coordinate_refines ⟨0,1000000⟩
            (polarCxxUnitComplement current) coefficient rest required narrowed
            hreflect.1 hreflect.2.1 hreflect.2.2 hstep
          have hresult := polar_cxx_unit_complement_preserves narrowed
            hmiddle.1 hmiddle.2.1 hmiddle.2.2
          cases hupdate
          exact hresult

def polarCxxApplyUnitUpdates (current : PolarCxxInterval) :
    List PolarCxxUnitUpdate → Option PolarCxxInterval
  | [] => some current
  | update :: rest =>
      match polarCxxApplyUnitUpdate current update with
      | none => none
      | some next => polarCxxApplyUnitUpdates next rest

theorem polar_cxx_unit_updates_preserve
    (current : PolarCxxInterval) (updates : List PolarCxxUnitUpdate)
    (result : PolarCxxInterval)
    (hcurrent : 0 ≤ current.lo ∧ current.lo ≤ current.hi ∧
      current.hi ≤ 1000000)
    (hupdates : polarCxxApplyUnitUpdates current updates = some result) :
    0 ≤ result.lo ∧ result.lo ≤ result.hi ∧ result.hi ≤ 1000000 := by
  induction updates generalizing current result with
  | nil =>
      simp [polarCxxApplyUnitUpdates] at hupdates
      cases hupdates
      exact hcurrent
  | cons update rest ih =>
      simp only [polarCxxApplyUnitUpdates] at hupdates
      cases hstep : polarCxxApplyUnitUpdate current update with
      | none => simp [hstep] at hupdates
      | some next =>
          simp [hstep] at hupdates
          have hnext := polar_cxx_unit_update_preserves
            current update next hcurrent hstep
          exact ih next result hnext hupdates

def polarPlacedCenterX (xLo xHi : ℤ) : ℤ := polarCxxDown (xLo+xHi) 4
def polarPlacedCenterZ (zLo zHi : ℤ) : ℤ := polarCxxDown (2000000+zLo+zHi) 4
def polarPlacedDx (xLo xHi : ℤ) : ℤ :=
  max (polarPlacedCenterX xLo xHi-polarCxxDown xLo 2)
    (polarCxxUp xHi 2-polarPlacedCenterX xLo xHi)
def polarPlacedDz (zLo zHi : ℤ) : ℤ :=
  max (polarPlacedCenterZ zLo zHi-polarCxxDown (1000000+zLo) 2)
    (polarCxxUp (1000000+zHi) 2-polarPlacedCenterZ zLo zHi)
def polarPlacedWitnessDy (lowerLo lowerHi upperLo upperHi : ℤ) : ℤ :=
  polarCxxUp (max (abs (lowerLo+upperLo)) (abs (lowerHi+upperHi))) 2
def polarPlacedWitnessSpan (lowerLo upperHi : ℤ) : ℤ := upperHi-lowerLo

/-- A product of two real intervals is enclosed by the minimum and maximum
of its four corner products. -/
theorem polar_interval_product_corners {a b c d x y : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  by_cases habEq : a = b
  · subst b
    have hx : x = a := by linarith
    subst x
    simp only [min_self, max_self]
    by_cases ha : 0 ≤ a
    · have hacd : a*c ≤ a*d := mul_le_mul_of_nonneg_left hcd ha
      have hacy : a*c ≤ a*y := mul_le_mul_of_nonneg_left hcy ha
      have hayd : a*y ≤ a*d := mul_le_mul_of_nonneg_left hyd ha
      rw [min_eq_left hacd, max_eq_right hacd]
      exact ⟨hacy, hayd⟩
    · have ha0 : a ≤ 0 := le_of_not_ge ha
      have hadc : a*d ≤ a*c := mul_le_mul_of_nonpos_left hcd ha0
      have hady : a*d ≤ a*y := mul_le_mul_of_nonpos_left hyd ha0
      have hayc : a*y ≤ a*c := mul_le_mul_of_nonpos_left hcy ha0
      rw [min_eq_right hadc, max_eq_left hadc]
      exact ⟨hady, hayc⟩
  · by_cases hcdEq : c = d
    · subst d
      have hy : y = c := by linarith
      subst y
      simp only [min_self, max_self]
      by_cases hc : 0 ≤ c
      · have hac : a*c ≤ x*c := mul_le_mul_of_nonneg_right hax hc
        have hbc : x*c ≤ b*c := mul_le_mul_of_nonneg_right hxb hc
        have habc : a*c ≤ b*c := mul_le_mul_of_nonneg_right hab hc
        rw [min_eq_left habc, max_eq_right habc]
        exact ⟨hac, hbc⟩
      · have hc0 : c ≤ 0 := le_of_not_ge hc
        have hbc : b*c ≤ x*c := mul_le_mul_of_nonpos_right hxb hc0
        have hac : x*c ≤ a*c := mul_le_mul_of_nonpos_right hax hc0
        have hbac : b*c ≤ a*c := mul_le_mul_of_nonpos_right hab hc0
        rw [min_eq_right hbac, max_eq_left hbac]
        exact ⟨hbc, hac⟩
    · have hablt : a < b := lt_of_le_of_ne hab habEq
      have hcdlt : c < d := lt_of_le_of_ne hcd hcdEq
      let w00 : ℝ := (b-x)*(d-y)
      let w01 : ℝ := (b-x)*(y-c)
      let w10 : ℝ := (x-a)*(d-y)
      let w11 : ℝ := (x-a)*(y-c)
      let width : ℝ := (b-a)*(d-c)
      let cornerLo : ℝ := min (min (a*c) (a*d)) (min (b*c) (b*d))
      let cornerHi : ℝ := max (max (a*c) (a*d)) (max (b*c) (b*d))
      have hw00 : 0 ≤ w00 := mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hyd)
      have hw01 : 0 ≤ w01 := mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hcy)
      have hw10 : 0 ≤ w10 := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hyd)
      have hw11 : 0 ≤ w11 := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hcy)
      have hwsum : w00+w01+w10+w11 = width := by
        dsimp [w00,w01,w10,w11,width]
        ring
      have hbilinear : x*y*width = w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) := by
        dsimp [w00,w01,w10,w11,width]
        ring
      have hlo_ac : cornerLo ≤ a*c := by
        dsimp [cornerLo]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have hlo_ad : cornerLo ≤ a*d := by
        dsimp [cornerLo]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have hlo_bc : cornerLo ≤ b*c := by
        dsimp [cornerLo]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hlo_bd : cornerLo ≤ b*d := by
        dsimp [cornerLo]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hhi_ac : a*c ≤ cornerHi := by
        dsimp [cornerHi]
        exact (le_max_left _ _).trans (le_max_left _ _)
      have hhi_ad : a*d ≤ cornerHi := by
        dsimp [cornerHi]
        exact (le_max_right _ _).trans (le_max_left _ _)
      have hhi_bc : b*c ≤ cornerHi := by
        dsimp [cornerHi]
        exact (le_max_left _ _).trans (le_max_right _ _)
      have hhi_bd : b*d ≤ cornerHi := by
        dsimp [cornerHi]
        exact (le_max_right _ _).trans (le_max_right _ _)
      have hlo00 : cornerLo*w00 ≤ w00*(a*c) := by
        calc
          cornerLo*w00 = w00*cornerLo := by ring
          _ ≤ w00*(a*c) := mul_le_mul_of_nonneg_left hlo_ac hw00
      have hlo01 : cornerLo*w01 ≤ w01*(a*d) := by
        calc
          cornerLo*w01 = w01*cornerLo := by ring
          _ ≤ w01*(a*d) := mul_le_mul_of_nonneg_left hlo_ad hw01
      have hlo10 : cornerLo*w10 ≤ w10*(b*c) := by
        calc
          cornerLo*w10 = w10*cornerLo := by ring
          _ ≤ w10*(b*c) := mul_le_mul_of_nonneg_left hlo_bc hw10
      have hlo11 : cornerLo*w11 ≤ w11*(b*d) := by
        calc
          cornerLo*w11 = w11*cornerLo := by ring
          _ ≤ w11*(b*d) := mul_le_mul_of_nonneg_left hlo_bd hw11
      have hweighted_lo : cornerLo*(w00+w01+w10+w11) ≤
          w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) := by
        calc
          cornerLo*(w00+w01+w10+w11) =
              (cornerLo*w00+cornerLo*w01)+(cornerLo*w10+cornerLo*w11) := by ring
          _ ≤ (w00*(a*c)+w01*(a*d))+(w10*(b*c)+w11*(b*d)) := by
            exact add_le_add
              (add_le_add hlo00 hlo01) (add_le_add hlo10 hlo11)
          _ = w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) := by ring
      have hweighted_hi : w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) ≤
          cornerHi*(w00+w01+w10+w11) := by
        calc
          w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) =
              (w00*(a*c)+w01*(a*d))+(w10*(b*c)+w11*(b*d)) := by ring
          _ ≤ (w00*cornerHi+w01*cornerHi)+(w10*cornerHi+w11*cornerHi) := by
            exact add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hhi_ac hw00)
                (mul_le_mul_of_nonneg_left hhi_ad hw01))
              (add_le_add (mul_le_mul_of_nonneg_left hhi_bc hw10)
                (mul_le_mul_of_nonneg_left hhi_bd hw11))
          _ = cornerHi*(w00+w01+w10+w11) := by ring
      have hwidth : 0 < width := mul_pos (sub_pos.mpr hablt) (sub_pos.mpr hcdlt)
      have hmul_lo : cornerLo*width ≤ x*y*width := by
        calc
          cornerLo*width = cornerLo*(w00+w01+w10+w11) := by rw [hwsum]
          _ ≤ w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) := hweighted_lo
          _ = x*y*width := hbilinear.symm
      have hmul_hi : x*y*width ≤ cornerHi*width := by
        calc
          x*y*width = w00*(a*c)+w01*(a*d)+w10*(b*c)+w11*(b*d) := hbilinear
          _ ≤ cornerHi*(w00+w01+w10+w11) := hweighted_hi
          _ = cornerHi*width := by rw [hwsum]
      have hlo : cornerLo ≤ x*y := by
        by_contra hnot
        have hpositive : 0 < (cornerLo-x*y)*width :=
          mul_pos (sub_pos.mpr (lt_of_not_ge hnot)) hwidth
        nlinarith [hmul_lo]
      have hhi : x*y ≤ cornerHi := by
        by_contra hnot
        have hpositive : 0 < (x*y-cornerHi)*width :=
          mul_pos (sub_pos.mpr (lt_of_not_ge hnot)) hwidth
        nlinarith [hmul_hi]
      change cornerLo ≤ x*y ∧ x*y ≤ cornerHi
      exact ⟨hlo,hhi⟩

theorem polar_sphere_line_square {u p k x z h : ℝ}
    (hn : u^2+p^2+k^2 = 1) :
    (k*x+u*h)^2+(k*z+p*h)^2+(k*h)^2 =
    (h+k*(u*x+p*z))^2 + k^2*(x^2+z^2-(u*x+p*z)^2) := by
  calc
    _ = k^2*(x^2+z^2)+2*k*(u*x+p*z)*h+(u^2+p^2+k^2)*h^2 := by ring
    _ = _ := by rw [hn]; ring

/-- A point of the sphere on a material line forces the perpendicular
distance squared of that line to be at most the squared sphere radius. -/
theorem polar_sphere_line_margin_nonneg {u p k x z h radius : ℝ}
    (hn : u^2+p^2+k^2 = 1) (hk : 0 < k)
    (hinside : (k*x+u*h)^2+(k*z+p*h)^2+(k*h)^2 ≤ k^2*radius^2) :
    0 ≤ radius^2-(x^2+z^2-(u*x+p*z)^2) := by
  have hidentity := polar_sphere_line_square (u := u) (p := p) (k := k)
    (x := x) (z := z) (h := h) hn
  have hk2 : 0 < k^2 := sq_pos_of_pos hk
  by_contra hbad
  have hmargin : radius^2-(x^2+z^2-(u*x+p*z)^2) < 0 := by linarith
  have hproduct : 0 < k^2*((x^2+z^2-(u*x+p*z)^2)-radius^2) :=
    mul_pos hk2 (sub_pos.mpr (by linarith))
  nlinarith [hidentity, hinside, hproduct,
    sq_nonneg (h+k*(u*x+p*z))]

/-- The intersection of a sphere with a material line lies in the exact
height interval obtained by completing the square. This is the geometric
step used before interval rounding in the polar sphere-section cover. -/
theorem polar_sphere_line_height_section {u p k x z h radius : ℝ}
    (hn : u^2+p^2+k^2 = 1) (hk : 0 < k)
    (hinside : (k*x+u*h)^2+(k*z+p*h)^2+(k*h)^2 ≤ k^2*radius^2) :
    3-k*(u*x+p*z)-k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) ≤ 3+h ∧
      3+h ≤ 3-k*(u*x+p*z)+k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) := by
  have hidentity := polar_sphere_line_square (u := u) (p := p) (k := k)
    (x := x) (z := z) (h := h) hn
  have hmargin := polar_sphere_line_margin_nonneg hn hk hinside
  have hk0 : 0 ≤ k := hk.le
  have hroot : 0 ≤ Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) :=
    Real.sqrt_nonneg _
  have hbound :
      (h+k*(u*x+p*z))^2 ≤
        (k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)))^2 := by
    calc
      (h+k*(u*x+p*z))^2 ≤
          k^2*(radius^2-(x^2+z^2-(u*x+p*z)^2)) := by
        nlinarith [hidentity, hinside]
      _ = (k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)))^2 := by
        rw [mul_pow, Real.sq_sqrt hmargin]
  have habs :
      |h+k*(u*x+p*z)| ≤
        k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) := by
    rw [abs_le]
    constructor <;> nlinarith [hbound, mul_nonneg hk0 hroot]
  have hlow := (abs_le.mp habs).1
  have hhigh := (abs_le.mp habs).2
  constructor <;> linarith

/-- Every height in the completed-square interval really lies inside the
sphere, giving the reverse implication needed when deleting a line interval. -/
theorem polar_sphere_line_interval_inside_ball {u p k x z h radius : ℝ}
    (hn : u^2+p^2+k^2 = 1) (hk : 0 < k)
    (hmargin : 0 ≤ radius^2-(x^2+z^2-(u*x+p*z)^2))
    (hinterval :
      3-k*(u*x+p*z)-k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) ≤ 3+h ∧
      3+h ≤ 3-k*(u*x+p*z)+k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2))) :
    (k*x+u*h)^2+(k*z+p*h)^2+(k*h)^2 ≤ k^2*radius^2 := by
  have hleft : 0 ≤ k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2))
      -(h+k*(u*x+p*z)) := by
    linarith [hinterval.2]
  have hright : 0 ≤ k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2))
      +(h+k*(u*x+p*z)) := by
    linarith [hinterval.1]
  have hproduct := mul_nonneg hleft hright
  have hsquare : (h+k*(u*x+p*z))^2 ≤
      (k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)))^2 := by
    have hk0 : 0 ≤ k := hk.le
    nlinarith [hproduct, hk0]
  have hsquare' := hsquare
  rw [mul_pow, Real.sq_sqrt hmargin] at hsquare'
  have hidentity := polar_sphere_line_square (u := u) (p := p) (k := k)
    (x := x) (z := z) (h := h) hn
  rw [hidentity]
  nlinarith [hsquare']

/-- A common interval formed from an outer center enclosure and a lower
half-width is contained in every exact sphere-line interval in those bounds. -/
theorem polar_common_sphere_interval_inside
    (centerLo centerHi half center exactHalf y : ℝ)
    (hcenterLo : centerLo ≤ center) (hcenterHi : center ≤ centerHi)
    (hhalf : half ≤ exactHalf)
    (hy : centerHi-half ≤ y ∧ y ≤ centerLo+half) :
    center-exactHalf ≤ y ∧ y ≤ center+exactHalf := by
  constructor <;> linarith

/-- Thus every point of the common interval returned by the sphere-section
routine is actually inside the forbidden ball, once its interval enclosures
are sound. -/
theorem polar_sphere_section_box_interval_sound {u p k x z radius y centerLo centerHi half : ℝ}
    (hn : u^2+p^2+k^2 = 1) (hk : 0 < k)
    (hmargin : 0 ≤ radius^2-(x^2+z^2-(u*x+p*z)^2))
    (hcenterLo : centerLo ≤ 3-k*(u*x+p*z))
    (hcenterHi : 3-k*(u*x+p*z) ≤ centerHi)
    (hhalf : half ≤ k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)))
    (hy : centerHi-half ≤ y ∧ y ≤ centerLo+half) :
    (k*x+u*(y-3))^2+(k*z+p*(y-3))^2+(k*(y-3))^2 ≤ k^2*radius^2 := by
  have hactual := polar_common_sphere_interval_inside centerLo centerHi half
    (3-k*(u*x+p*z)) (k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2))) y
    hcenterLo hcenterHi hhalf hy
  have hheight :
      3-k*(u*x+p*z)-k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) ≤ 3+(y-3) ∧
      3+(y-3) ≤ 3-k*(u*x+p*z)+k*Real.sqrt (radius^2-(x^2+z^2-(u*x+p*z)^2)) := by
    constructor <;> linarith [hactual.1, hactual.2]
  exact polar_sphere_line_interval_inside_ball hn hk hmargin hheight

/-- One greedy bit of the C++ integer square-root routine. -/
def polarSqrtStep (value root bit : ℕ) : ℕ :=
  if (root+bit)^2 ≤ value then root+bit else root

/-- Process bits from high to low, matching `integer_sqrt`'s 2^30,...,2^0
loop for the nonnegative table inputs. -/
def polarSqrtLoop (value : ℕ) : ℕ → ℕ → ℕ
  | 0, root => root
  | n+1, root => polarSqrtLoop value n (polarSqrtStep value root (2^n))

def polarGreedySqrt (value : ℕ) : ℕ := polarSqrtLoop value 31 0

/-- The bin chosen by the C++ sphere table after its positive-available
guard: floor(available/500), clamped to the last of 801 entries. -/
def polarCxxSphereBin (available : ℕ) : ℕ := min (available/500) 800

def polarCxxSphereBinInt (available : ℤ) : ℕ :=
  min (Int.toNat (available/500)) 800

theorem polar_sqrt_step_preserves_lower_bound (value root bit : ℕ)
    (hroot : root^2 ≤ value) : (polarSqrtStep value root bit)^2 ≤ value := by
  unfold polarSqrtStep
  split_ifs with h
  · exact h
  · exact hroot

theorem polar_sqrt_loop_preserves_lower_bound (value n root : ℕ)
    (hroot : root^2 ≤ value) : (polarSqrtLoop value n root)^2 ≤ value := by
  induction n generalizing root with
  | zero => simpa [polarSqrtLoop] using hroot
  | succ n ih =>
      simpa [polarSqrtLoop] using
        ih (polarSqrtStep value root (2^n))
          (polar_sqrt_step_preserves_lower_bound value root (2^n) hroot)

/-- The greedy bit loop returns the largest feasible root in the representable
range `[root, root + 2^n)`, not just a value whose square is small enough. -/
theorem polar_sqrt_loop_spec (value n root : ℕ) (hroot : root^2 ≤ value) :
    root ≤ polarSqrtLoop value n root ∧
    polarSqrtLoop value n root < root+2^n ∧
    (polarSqrtLoop value n root)^2 ≤ value ∧
    ∀ candidate, polarSqrtLoop value n root < candidate →
      candidate < root+2^n → value < candidate^2 := by
  induction n generalizing root with
  | zero =>
      simp only [polarSqrtLoop, pow_zero, Nat.add_one]
      refine ⟨le_rfl, ?_, hroot, ?_⟩
      · omega
      · intro candidate hlt hltUpper
        omega
  | succ n ih =>
      have hpow : 2^(n+1) = 2^n+2^n := by rw [pow_succ]; ring
      by_cases htake : (root+2^n)^2 ≤ value
      · have hstep : polarSqrtStep value root (2^n) = root+2^n := by
          simp [polarSqrtStep, htake]
        have hinner := ih (root+2^n) htake
        rw [polarSqrtLoop, hstep]
        rcases hinner with ⟨hlower, hupper, hsquare, hmax⟩
        refine ⟨by omega, ?_, hsquare, ?_⟩
        · rw [hpow]
          omega
        · intro candidate hlt hltUpper
          have hcandidateUpper : candidate < (root+2^n)+2^n := by
            rw [hpow] at hltUpper
            omega
          exact hmax candidate hlt hcandidateUpper
      · have hfail : value < (root+2^n)^2 := by omega
        have hstep : polarSqrtStep value root (2^n) = root := by
          simp [polarSqrtStep, not_le_of_gt hfail]
        have hinner := ih root hroot
        rw [polarSqrtLoop, hstep]
        rcases hinner with ⟨hlower, hupper, hsquare, hmax⟩
        refine ⟨hlower, ?_, hsquare, ?_⟩
        · rw [hpow]
          omega
        · intro candidate hlt hltUpper
          by_cases hmid : candidate < root+2^n
          · exact hmax candidate hlt hmid
          · have hcandidate : root+2^n ≤ candidate := by omega
            have hsquareMono : (root+2^n)^2 ≤ candidate^2 := by gcongr
            omega

theorem polar_greedy_sqrt_square_le (value : ℕ) :
    (polarGreedySqrt value)^2 ≤ value := by
  exact polar_sqrt_loop_preserves_lower_bound value 31 0 (by norm_num)

theorem polar_greedy_sqrt_succ_square_gt (value : ℕ)
    (hvalue : value < 2^62) : value < (polarGreedySqrt value+1)^2 := by
  have hspec := polar_sqrt_loop_spec value 31 0 (by norm_num)
  rcases hspec with ⟨_, hroot_lt, _, hmax⟩
  have hroot_lt' : polarGreedySqrt value < 2^31 := by
    simpa [polarGreedySqrt] using hroot_lt
  by_cases hsmall : polarGreedySqrt value+1 < 2^31
  · have hsmall' : polarSqrtLoop value 31 0+1 < 2^31 := by
      simpa [polarGreedySqrt] using hsmall
    have hupper := hmax (polarSqrtLoop value 31 0+1) (by omega) hsmall'
    simpa [polarGreedySqrt] using hupper
  · have heq : polarGreedySqrt value+1 = 2^31 := by omega
    have hpow : (2^31 : ℕ)^2 = 2^62 := by norm_num
    rw [heq, hpow]
    exact hvalue

/-- Natural-number model of the C++ square-root routine on nonnegative input. -/
def polarCxxIntegerSqrt (value : ℤ) : ℤ :=
  (polarGreedySqrt value.toNat : ℕ)

theorem polar_cxx_integer_sqrt_square_le (value : ℤ) (hvalue : 0 ≤ value) :
    polarCxxIntegerSqrt value ^ 2 ≤ value := by
  have hNat := polar_greedy_sqrt_square_le value.toNat
  have hInt : (polarGreedySqrt value.toNat : ℤ)^2 ≤ (value.toNat : ℤ) := by
    exact_mod_cast hNat
  rw [Int.toNat_of_nonneg hvalue] at hInt
  exact hInt

theorem polar_cxx_integer_sqrt_succ_square_gt (value : ℤ)
    (hvalue : 0 ≤ value) (hsize : value.toNat < 2^62) :
    value < (polarCxxIntegerSqrt value+1)^2 := by
  have hNat := polar_greedy_sqrt_succ_square_gt value.toNat hsize
  have hInt : (value.toNat : ℤ) <
      ((polarGreedySqrt value.toNat+1 : ℕ) : ℤ)^2 := by
    exact_mod_cast hNat
  rw [Int.toNat_of_nonneg hvalue] at hInt
  simpa [polarCxxIntegerSqrt, Int.natCast_add] using hInt

/-- The C++ greedy bit loop returns the exact floor square root on every
nonnegative signed-integer input below its 2^62 limit. -/
theorem polar_cxx_integer_sqrt_floor_exact (value : ℤ)
    (hvalue : 0 ≤ value) (hsize : value < (2 : ℤ)^62) :
    polarCxxIntegerSqrt value ^ 2 ≤ value ∧
      value < (polarCxxIntegerSqrt value+1)^2 := by
  have hsizeCast : (value.toNat : ℤ) < (2 : ℤ)^62 := by
    rw [Int.toNat_of_nonneg hvalue]
    exact hsize
  have hsizeNat : value.toNat < 2^62 := by exact_mod_cast hsizeCast
  exact ⟨polar_cxx_integer_sqrt_square_le value hvalue,
    polar_cxx_integer_sqrt_succ_square_gt value hvalue hsizeNat⟩

theorem polar_cxx_integer_sqrt_pos_of_one_le (value : ℤ)
    (hvalue : 1 ≤ value) (hsize : value < (2 : ℤ)^62) :
    0 < polarCxxIntegerSqrt value := by
  have hnonneg : 0 ≤ value := by omega
  have hfloor := polar_cxx_integer_sqrt_floor_exact value hnonneg hsize
  have hrootNonneg : 0 ≤ polarCxxIntegerSqrt value := by
    unfold polarCxxIntegerSqrt
    positivity
  by_contra hnot
  have hrootZero : polarCxxIntegerSqrt value = 0 := by omega
  rw [hrootZero] at hfloor
  norm_num at hfloor
  omega

theorem polar_cxx_integer_sqrt_positive_of_scaled_root_range
    (radicand : ℤ) (hradLo : 1 ≤ radicand*1000000)
    (hradHi : radicand*1000000 < (2:ℤ)^62) :
    0 < polarCxxIntegerSqrt (radicand*1000000) :=
  polar_cxx_integer_sqrt_pos_of_one_le (radicand*1000000) hradLo hradHi

def polarCxxIntegerSqrtFloorSpec (value : ℤ) : Prop :=
  polarCxxIntegerSqrt value ^ 2 ≤ value ∧
    value < (polarCxxIntegerSqrt value+1)^2

theorem polar_sphere_table_root_bound (index : ℕ) :
    (polarGreedySqrt (index*500*1000000))^2 ≤ index*500*1000000 :=
  polar_greedy_sqrt_square_le _

theorem polar_sphere_table_root_succ_square_gt (index : ℕ) (hindex : index ≤ 800) :
    index*500*1000000 < (polarGreedySqrt (index*500*1000000)+1)^2 := by
  apply polar_greedy_sqrt_succ_square_gt
  nlinarith

theorem polar_cxx_sphere_bin_step_le (available : ℕ) :
    polarCxxSphereBin available * 500 ≤ available := by
  unfold polarCxxSphereBin
  exact (Nat.mul_le_mul_right 500 (Nat.min_le_left _ _)).trans
    (Nat.div_mul_le_self available 500)

theorem polar_int_div_toNat (available : ℤ) (havail : 0 ≤ available) :
    Int.toNat (available/500) = available.toNat/500 := by
  have hdivmod := Nat.mod_add_div available.toNat 500
  have hcast : (available.toNat%500 : ℤ) +
      500*(available.toNat/500 : ℤ) = available := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) hdivmod
    rw [Int.toNat_of_nonneg havail] at h
    exact_mod_cast h
  have hrem_nonneg : 0 ≤ (available.toNat%500 : ℤ) := Int.natCast_nonneg _
  have hrem_lt : (available.toNat%500 : ℤ) < 500 := by
    exact_mod_cast Nat.mod_lt available.toNat (by norm_num)
  have hquotient : available/500 = (available.toNat/500 : ℤ) := by
    exact (Int.ediv_emod_unique (a := available) (b := 500)
      (by norm_num : 0 < (500 : ℤ))).2 ⟨hcast,hrem_nonneg,hrem_lt⟩ |>.1
  have hcast_eq : ((available/500).toNat : ℤ) = (available.toNat/500 : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg havail (by norm_num))]
    exact hquotient
  exact_mod_cast hcast_eq

theorem polar_cxx_sphere_bin_matches_int (available : ℤ) (havail : 0 ≤ available) :
    polarCxxSphereBinInt available = polarCxxSphereBin available.toNat := by
  simp [polarCxxSphereBinInt, polarCxxSphereBin, polar_int_div_toNat available havail]

theorem polar_cxx_down_of_nonneg (numerator denominator : ℤ)
    (hn : 0 ≤ numerator) (hd : 0 < denominator) :
    polarCxxDown numerator denominator = numerator / denominator := by
  have hmod : 0 ≤ numerator % denominator :=
    Int.emod_nonneg _ (ne_of_gt hd)
  simp [polarCxxDown, Int.tdiv_eq_ediv_of_nonneg hn,
    Int.tmod_eq_emod_of_nonneg hn, hmod]

theorem polar_cxx_down_lower (numerator denominator : ℤ)
    (hn : 0 ≤ numerator) (hd : 0 < denominator) :
    denominator * polarCxxDown numerator denominator ≤ numerator := by
  rw [polar_cxx_down_of_nonneg numerator denominator hn hd]
  have hdivision := Int.emod_add_mul_ediv numerator denominator
  have hmod : 0 ≤ numerator % denominator :=
    Int.emod_nonneg _ (ne_of_gt hd)
  nlinarith

theorem polar_cxx_tmod_bounds (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    -denominator < numerator.tmod denominator ∧
      numerator.tmod denominator < denominator := by
  cases denominator with
  | ofNat d =>
      have hd_nat : 0 < d := by
        have hd' : (0 : ℤ) < (d : ℤ) := hd
        exact_mod_cast hd'
      cases numerator with
      | ofNat n =>
          change -(d : ℤ) < ((n % d : ℕ) : ℤ) ∧
            ((n % d : ℕ) : ℤ) < (d : ℤ)
          have hrem := Nat.mod_lt n hd_nat
          have hremI : ((n % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast hrem
          have hnonneg : 0 ≤ ((n % d : ℕ) : ℤ) := Int.natCast_nonneg _
          constructor <;> omega
      | negSucc n =>
          change -(d : ℤ) < -((n.succ % d : ℕ) : ℤ) ∧
            -((n.succ % d : ℕ) : ℤ) < (d : ℤ)
          have hrem := Nat.mod_lt n.succ hd_nat
          have hremI : ((n.succ % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast hrem
          have hnonneg : 0 ≤ ((n.succ % d : ℕ) : ℤ) := Int.natCast_nonneg _
          constructor <;> omega
  | negSucc d =>
      have : ¬ 0 < (Int.negSucc d : ℤ) := by norm_num
      exact False.elim (this hd)

theorem polar_cxx_down_lower_all (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    denominator*polarCxxDown numerator denominator ≤ numerator := by
  have hdivision := Int.tmod_add_mul_tdiv numerator denominator
  have hrem := polar_cxx_tmod_bounds numerator denominator hd
  by_cases hnegative : numerator.tmod denominator < 0
  · rw [show polarCxxDown numerator denominator = numerator.tdiv denominator-1 by
      simp [polarCxxDown, hnegative]]
    nlinarith [hdivision, hrem.1]
  · have hnonneg : 0 ≤ numerator.tmod denominator := by omega
    rw [show polarCxxDown numerator denominator = numerator.tdiv denominator by
      simp [polarCxxDown, not_lt_of_ge hnonneg]]
    nlinarith [hdivision, hnonneg]

theorem polar_cxx_down_upper_all (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    numerator < denominator*(polarCxxDown numerator denominator+1) := by
  have hdivision := Int.tmod_add_mul_tdiv numerator denominator
  have hrem := polar_cxx_tmod_bounds numerator denominator hd
  by_cases hnegative : numerator.tmod denominator < 0
  · rw [show polarCxxDown numerator denominator = numerator.tdiv denominator-1 by
      simp [polarCxxDown, hnegative]]
    nlinarith [hdivision, hnegative]
  · have hnonneg : 0 ≤ numerator.tmod denominator := by omega
    rw [show polarCxxDown numerator denominator = numerator.tdiv denominator by
      simp [polarCxxDown, not_lt_of_ge hnonneg]]
    nlinarith [hdivision, hrem.2]

theorem polar_cxx_up_upper_all (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    numerator ≤ denominator*polarCxxUp numerator denominator := by
  have hdivision := Int.tmod_add_mul_tdiv numerator denominator
  have hrem := polar_cxx_tmod_bounds numerator denominator hd
  by_cases hpositive : 0 < numerator.tmod denominator
  · rw [show polarCxxUp numerator denominator = numerator.tdiv denominator+1 by
      simp [polarCxxUp, hpositive]]
    nlinarith [hdivision, hrem.2]
  · have hnonpos : numerator.tmod denominator ≤ 0 := by omega
    rw [show polarCxxUp numerator denominator = numerator.tdiv denominator by
      simp [polarCxxUp, not_lt_of_ge hnonpos]]
    nlinarith [hdivision, hnonpos]

theorem polar_cxx_down_scaled_quotient_lower (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    (polarCxxDown numerator denominator : ℝ)/1000000 ≤
      (numerator : ℝ)/((denominator : ℝ)*1000000) := by
  have hdReal : (0:ℝ)<denominator := by exact_mod_cast hd
  have hmulInt := polar_cxx_down_lower_all numerator denominator hd
  have hmulReal : (denominator : ℝ)*(polarCxxDown numerator denominator : ℝ) ≤
      (numerator : ℝ) := by exact_mod_cast hmulInt
  have hmulReal' : (polarCxxDown numerator denominator : ℝ)*(denominator : ℝ) ≤
      (numerator : ℝ) := by nlinarith [hmulReal]
  have hdiv : (polarCxxDown numerator denominator : ℝ) ≤
      (numerator : ℝ)/denominator := (le_div_iff₀ hdReal).2 hmulReal'
  calc
    _ ≤ ((numerator : ℝ)/denominator)/1000000 :=
      div_le_div_of_nonneg_right hdiv (by norm_num)
    _ = (numerator : ℝ)/((denominator : ℝ)*1000000) := by
      field_simp [ne_of_gt hdReal]

theorem polar_cxx_up_scaled_quotient_upper (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    (numerator : ℝ)/((denominator : ℝ)*1000000) ≤
      (polarCxxUp numerator denominator : ℝ)/1000000 := by
  have hdReal : (0:ℝ)<denominator := by exact_mod_cast hd
  have hmulInt := polar_cxx_up_upper_all numerator denominator hd
  have hmulReal : (numerator : ℝ) ≤
      (denominator : ℝ)*(polarCxxUp numerator denominator : ℝ) := by
    exact_mod_cast hmulInt
  have hmulReal' : (numerator : ℝ) ≤
      (polarCxxUp numerator denominator : ℝ)*(denominator : ℝ) := by
    nlinarith [hmulReal]
  have hdiv : (numerator : ℝ)/denominator ≤
      (polarCxxUp numerator denominator : ℝ) := (div_le_iff₀ hdReal).2 hmulReal'
  calc
    (numerator : ℝ)/((denominator : ℝ)*1000000) =
        ((numerator : ℝ)/denominator)/1000000 := by
      field_simp [ne_of_gt hdReal]
    _ ≤ (polarCxxUp numerator denominator : ℝ)/1000000 :=
      div_le_div_of_nonneg_right hdiv (by norm_num)

theorem polarCxxRestrictPositive_retains_point
    (coordinate value : PolarCxxInterval) (weight : ℤ)
    (x exactValue : ℝ) (hweight : 0 < weight)
    (hcoordinate : polarCxxContains coordinate x)
    (hvalue : polarCxxContains value exactValue)
    (hquotient : x=exactValue*1000000/(weight:ℝ)) :
    polarCxxContains (polarCxxRestrictPositive coordinate value weight) x := by
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hweightReal : (0:ℝ)<weight := by exact_mod_cast hweight
  have hvalueLo : (value.lo:ℝ) ≤ exactValue*1000000 :=
    (div_le_iff₀ hscale).mp hvalue.1
  have hvalueHi : exactValue*1000000 ≤ (value.hi:ℝ) :=
    (le_div_iff₀ hscale).mp hvalue.2
  have hdivLo := div_le_div_of_nonneg_right hvalueLo hweightReal.le
  have hdivHi := div_le_div_of_nonneg_right hvalueHi hweightReal.le
  have hroundLo := polar_cxx_down_scaled_quotient_lower
    (value.lo*1000000) weight hweight
  have hroundHi := polar_cxx_up_scaled_quotient_upper
    (value.hi*1000000) weight hweight
  have hratioLo : ((value.lo*1000000:ℤ):ℝ)/((weight:ℝ)*1000000) =
      (value.lo:ℝ)/(weight:ℝ) := by
    push_cast
    field_simp [ne_of_gt hweightReal]
  have hratioHi : ((value.hi*1000000:ℤ):ℝ)/((weight:ℝ)*1000000) =
      (value.hi:ℝ)/(weight:ℝ) := by
    push_cast
    field_simp [ne_of_gt hweightReal]
  have hdown : (polarCxxDown (value.lo*1000000) weight : ℝ)/1000000 ≤ x := by
    calc
      _ ≤ ((value.lo*1000000:ℤ):ℝ)/((weight:ℝ)*1000000) := hroundLo
      _ = (value.lo:ℝ)/(weight:ℝ) := hratioLo
      _ ≤ (exactValue*1000000)/(weight:ℝ) := hdivLo
      _ = x := hquotient.symm
  have hup : x ≤ (polarCxxUp (value.hi*1000000) weight : ℝ)/1000000 := by
    calc
      x = (exactValue*1000000)/(weight:ℝ) := hquotient
      _ ≤ (value.hi:ℝ)/(weight:ℝ) := hdivHi
      _ = ((value.hi*1000000:ℤ):ℝ)/((weight:ℝ)*1000000) := hratioHi.symm
      _ ≤ (polarCxxUp (value.hi*1000000) weight : ℝ)/1000000 := hroundHi
  have hlowerScaled :
      ((max coordinate.lo (polarCxxDown (value.lo*1000000) weight) : ℤ) : ℝ)
        ≤ x*1000000 := by
    rw [Int.cast_max]
    exact max_le
      ((div_le_iff₀ hscale).mp hcoordinate.1)
      ((div_le_iff₀ hscale).mp hdown)
  have hupperScaled :
      x*1000000 ≤
        ((min coordinate.hi (polarCxxUp (value.hi*1000000) weight) : ℤ) : ℝ) := by
    rw [Int.cast_min]
    exact le_min
      ((le_div_iff₀ hscale).mp hcoordinate.2)
      ((le_div_iff₀ hscale).mp hup)
  change ((max coordinate.lo (polarCxxDown (value.lo*1000000) weight) : ℤ) : ℝ)/1000000 ≤ x ∧
    x ≤ ((min coordinate.hi (polarCxxUp (value.hi*1000000) weight) : ℤ) : ℝ)/1000000
  exact ⟨(div_le_iff₀ hscale).2 hlowerScaled,
    (le_div_iff₀ hscale).2 hupperScaled⟩

theorem polar_cxx_up_lower_all (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    denominator*(polarCxxUp numerator denominator-1) < numerator := by
  have hdivision := Int.tmod_add_mul_tdiv numerator denominator
  have hrem := polar_cxx_tmod_bounds numerator denominator hd
  by_cases hpositive : 0 < numerator.tmod denominator
  · rw [show polarCxxUp numerator denominator = numerator.tdiv denominator+1 by
      simp [polarCxxUp, hpositive]]
    nlinarith [hdivision, hpositive]
  · have hnonpos : numerator.tmod denominator ≤ 0 := by omega
    rw [show polarCxxUp numerator denominator = numerator.tdiv denominator by
      simp [polarCxxUp, not_lt_of_ge hnonpos]]
    nlinarith [hdivision, hrem.1]

theorem polar_cxx_rational_bounds_sound (numerator denominator : ℤ)
    (hd : 0 < denominator) :
    (polarCxxDown (numerator*1000000) denominator : ℝ)/1000000 ≤
        (numerator : ℝ)/denominator ∧
      (numerator : ℝ)/denominator ≤
        (polarCxxUp (numerator*1000000) denominator : ℝ)/1000000 := by
  have hdownInt := polar_cxx_down_lower_all (numerator*1000000) denominator hd
  have hdownReal : (denominator : ℝ)*(polarCxxDown (numerator*1000000) denominator : ℝ) ≤
      (numerator : ℝ)*1000000 := by exact_mod_cast hdownInt
  have hupInt := polar_cxx_up_upper_all (numerator*1000000) denominator hd
  have hupReal : (numerator : ℝ)*1000000 ≤
      (denominator : ℝ)*(polarCxxUp (numerator*1000000) denominator : ℝ) := by
    exact_mod_cast hupInt
  have hdReal : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hlow : (polarCxxDown (numerator*1000000) denominator : ℝ)/1000000 ≤
      (numerator : ℝ)/denominator := by
    field_simp [ne_of_gt hdReal]
    nlinarith [hdownReal]
  have hhigh : (numerator : ℝ)/denominator ≤
      (polarCxxUp (numerator*1000000) denominator : ℝ)/1000000 := by
    field_simp [ne_of_gt hdReal]
    nlinarith [hupReal]
  exact ⟨hlow,hhigh⟩

theorem polar_cxx_half_rounding_bounds (numerator : ℤ)
    (hnonneg : 0 ≤ numerator) (hcap : numerator ≤ 1000000) :
    0 ≤ polarCxxDown numerator 2 ∧ polarCxxDown numerator 2 ≤ 500000 ∧
      0 ≤ polarCxxUp numerator 2 ∧ polarCxxUp numerator 2 ≤ 500000 := by
  have hdown_eq := polar_cxx_down_of_nonneg numerator 2 hnonneg (by norm_num)
  have hdiv_nonneg : 0 ≤ numerator.tdiv 2 := Int.tdiv_nonneg hnonneg (by norm_num)
  have hdiv_eq : numerator.tdiv 2 = numerator/2 := Int.tdiv_eq_ediv_of_nonneg hnonneg
  have hdiv_upper : numerator/2 ≤ 500000 := by
    apply (Int.ediv_le_iff_le_mul (by norm_num : 0 < (2:ℤ))).2
    linarith
  have hdown_lower : 0 ≤ polarCxxDown numerator 2 := by
    rw [hdown_eq]
    exact Int.ediv_nonneg hnonneg (by norm_num)
  have hdown_upper : polarCxxDown numerator 2 ≤ 500000 := by
    rw [hdown_eq]
    exact hdiv_upper
  have hrem_nonneg : 0 ≤ numerator.tmod 2 := Int.tmod_nonneg 2 hnonneg
  have hup_nonneg : 0 ≤ polarCxxUp numerator 2 := by
    unfold polarCxxUp
    split_ifs with h
    · have hdiv0 : 0 ≤ numerator.tdiv 2 := Int.tdiv_nonneg hnonneg (by norm_num)
      omega
    · simpa using hdiv_nonneg
  have hup_upper : polarCxxUp numerator 2 ≤ 500000 := by
    have hup_lower := polar_cxx_up_lower_all numerator 2 (by norm_num)
    omega
  exact ⟨hdown_lower,hdown_upper,hup_nonneg,hup_upper⟩

theorem polar_cxx_half_rounding_bounds_two_units (numerator : ℤ)
    (hnonneg : 0 ≤ numerator) (hcap : numerator ≤ 2000000) :
    0 ≤ polarCxxDown numerator 2 ∧ polarCxxDown numerator 2 ≤ 1000000 ∧
      0 ≤ polarCxxUp numerator 2 ∧ polarCxxUp numerator 2 ≤ 1000000 := by
  have hdownEq := polar_cxx_down_of_nonneg numerator 2 hnonneg (by norm_num)
  have hdownNonneg : 0 ≤ polarCxxDown numerator 2 := by
    rw [hdownEq]
    exact Int.ediv_nonneg hnonneg (by norm_num)
  have hdownUpper : polarCxxDown numerator 2 ≤ 1000000 := by
    rw [hdownEq]
    apply (Int.ediv_le_iff_le_mul (by norm_num : 0 < (2:ℤ))).2
    linarith
  have hremNonneg : 0 ≤ numerator.tmod 2 := Int.tmod_nonneg 2 hnonneg
  have hdivNonneg : 0 ≤ numerator.tdiv 2 := Int.tdiv_nonneg hnonneg (by norm_num)
  have hupNonneg : 0 ≤ polarCxxUp numerator 2 := by
    unfold polarCxxUp
    split_ifs with h
    · omega
    · simpa using hdivNonneg
  have hupUpper : polarCxxUp numerator 2 ≤ 1000000 := by
    have hupLower := polar_cxx_up_lower_all numerator 2 (by norm_num)
    omega
  exact ⟨hdownNonneg,hdownUpper,hupNonneg,hupUpper⟩

theorem polar_cxx_quarter_rounding_bounds_four_units (numerator : ℤ)
    (hnonneg : 0 ≤ numerator) (hcap : numerator ≤ 4000000) :
    0 ≤ polarCxxDown numerator 4 ∧ polarCxxDown numerator 4 ≤ 1000000 := by
  have hdownEq := polar_cxx_down_of_nonneg numerator 4 hnonneg (by norm_num)
  rw [hdownEq]
  constructor
  · exact Int.ediv_nonneg hnonneg (by norm_num)
  · apply (Int.ediv_le_iff_le_mul (by norm_num : 0 < (4:ℤ))).2
    linarith

/-- The extrema used by `placed_wall_sphere` retain the original geometric
coordinate ranges under its directed half and quarter rounding. This is the
source-specific arithmetic bridge from the repeatedly intersected witness
intervals to the square-root input bounds. -/
theorem polar_placed_wall_geometry_ranges
    (xLo xHi zLo zHi lowerLo lowerHi upperLo upperHi : ℤ)
    (hxLo : 0 ≤ xLo) (hxOrd : xLo ≤ xHi) (hxHi : xHi ≤ 1000000)
    (hzLo : 0 ≤ zLo) (hzOrd : zLo ≤ zHi) (hzHi : zHi ≤ 1000000)
    (hlLo : -3000000 ≤ lowerLo) (hlOrd : lowerLo ≤ lowerHi)
    (hlHi : lowerHi ≤ -2000000)
    (huLo : 2000000 ≤ upperLo) (huOrd : upperLo ≤ upperHi)
    (huHi : upperHi ≤ 3000000) :
    0 ≤ polarPlacedDx xLo xHi ∧ polarPlacedDx xLo xHi ≤ 1000000 ∧
    0 ≤ polarPlacedDz zLo zHi ∧ polarPlacedDz zLo zHi ≤ 1000000 ∧
    0 ≤ polarPlacedWitnessDy lowerLo lowerHi upperLo upperHi ∧
      polarPlacedWitnessDy lowerLo lowerHi upperLo upperHi ≤ 1000000 ∧
    0 ≤ polarPlacedWitnessSpan lowerLo upperHi ∧
      polarPlacedWitnessSpan lowerLo upperHi ≤ 6000000 := by
  have hxSumLo : 0 ≤ xLo+xHi := by omega
  have hxSumHi : xLo+xHi ≤ 4000000 := by omega
  have hxCenter := polar_cxx_quarter_rounding_bounds_four_units
    (xLo+xHi) hxSumLo hxSumHi
  have hxLoHalf := polar_cxx_half_rounding_bounds_two_units
    xLo hxLo (by omega)
  have hxHiHalf := polar_cxx_half_rounding_bounds_two_units
    xHi (by omega) (by omega)
  have hxCenterBelowLo :
      polarCxxDown xLo 2 ≤ polarCxxDown (xLo+xHi) 4 := by
    have hcenterUpper := polar_cxx_down_upper_all (xLo+xHi) 4 (by norm_num)
    have hloLower := polar_cxx_down_lower_all xLo 2 (by norm_num)
    have hsum : 2*xLo ≤ xLo+xHi := by omega
    by_contra h
    have hlt : polarCxxDown (xLo+xHi) 4 + 1 ≤ polarCxxDown xLo 2 := by omega
    omega
  have hxCenterAboveHi :
      polarCxxDown (xLo+xHi) 4 ≤ polarCxxUp xHi 2 := by
    have hcenterLower := polar_cxx_down_lower_all (xLo+xHi) 4 (by norm_num)
    have hhiUpper := polar_cxx_up_upper_all xHi 2 (by norm_num)
    have hsum : xLo+xHi ≤ 2*xHi := by omega
    omega
  have hdxLeftLo :
      0 ≤ polarPlacedCenterX xLo xHi-polarCxxDown xLo 2 := by
    dsimp [polarPlacedCenterX]
    exact sub_nonneg.mpr hxCenterBelowLo
  have hdxLeftHi :
      polarPlacedCenterX xLo xHi-polarCxxDown xLo 2 ≤ 1000000 := by
    dsimp [polarPlacedCenterX]
    omega
  have hdxRightLo :
      0 ≤ polarCxxUp xHi 2-polarPlacedCenterX xLo xHi := by
    dsimp [polarPlacedCenterX]
    exact sub_nonneg.mpr hxCenterAboveHi
  have hdxRightHi :
      polarCxxUp xHi 2-polarPlacedCenterX xLo xHi ≤ 1000000 := by
    dsimp [polarPlacedCenterX]
    omega
  have hdxLo : 0 ≤ polarPlacedDx xLo xHi := by
    dsimp [polarPlacedDx]
    exact le_trans hdxLeftLo (le_max_left _ _)
  have hdxHi : polarPlacedDx xLo xHi ≤ 1000000 := by
    dsimp [polarPlacedDx]
    exact max_le hdxLeftHi hdxRightHi

  have hzSumLo : 0 ≤ 2000000+zLo+zHi := by omega
  have hzSumHi : 2000000+zLo+zHi ≤ 4000000 := by omega
  have hzCenter := polar_cxx_quarter_rounding_bounds_four_units
    (2000000+zLo+zHi) hzSumLo hzSumHi
  have hzLowArgLo : 0 ≤ 1000000+zLo := by omega
  have hzLowArgHi : 1000000+zLo ≤ 2000000 := by omega
  have hzHighArgLo : 0 ≤ 1000000+zHi := by omega
  have hzHighArgHi : 1000000+zHi ≤ 2000000 := by omega
  have hzLoHalf := polar_cxx_half_rounding_bounds_two_units
    (1000000+zLo) hzLowArgLo (by omega)
  have hzHiHalf := polar_cxx_half_rounding_bounds_two_units
    (1000000+zHi) hzHighArgLo (by omega)
  have hzCenterBelowLo :
      polarCxxDown (1000000+zLo) 2 ≤ polarCxxDown (2000000+zLo+zHi) 4 := by
    have hcenterUpper := polar_cxx_down_upper_all
      (2000000+zLo+zHi) 4 (by norm_num)
    have hloLower := polar_cxx_down_lower_all (1000000+zLo) 2 (by norm_num)
    have hscale : 2*(1000000+zLo) ≤ 2000000+zLo+zHi := by omega
    by_contra h
    have hlt : polarCxxDown (2000000+zLo+zHi) 4 + 1 ≤
        polarCxxDown (1000000+zLo) 2 := by omega
    omega
  have hzCenterAboveHi :
      polarCxxDown (2000000+zLo+zHi) 4 ≤ polarCxxUp (1000000+zHi) 2 := by
    have hcenterLower := polar_cxx_down_lower_all
      (2000000+zLo+zHi) 4 (by norm_num)
    have hhiUpper := polar_cxx_up_upper_all (1000000+zHi) 2 (by norm_num)
    have hscale : 2000000+zLo+zHi ≤ 2*(1000000+zHi) := by omega
    omega
  have hdzLeftLo :
      0 ≤ polarPlacedCenterZ zLo zHi-polarCxxDown (1000000+zLo) 2 := by
    dsimp [polarPlacedCenterZ]
    exact sub_nonneg.mpr hzCenterBelowLo
  have hdzLeftHi :
      polarPlacedCenterZ zLo zHi-polarCxxDown (1000000+zLo) 2 ≤ 1000000 := by
    dsimp [polarPlacedCenterZ]
    omega
  have hdzRightLo :
      0 ≤ polarCxxUp (1000000+zHi) 2-polarPlacedCenterZ zLo zHi := by
    dsimp [polarPlacedCenterZ]
    exact sub_nonneg.mpr hzCenterAboveHi
  have hdzRightHi :
      polarCxxUp (1000000+zHi) 2-polarPlacedCenterZ zLo zHi ≤ 1000000 := by
    dsimp [polarPlacedCenterZ]
    omega
  have hdzLo : 0 ≤ polarPlacedDz zLo zHi := by
    dsimp [polarPlacedDz]
    exact le_trans hdzLeftLo (le_max_left _ _)
  have hdzHi : polarPlacedDz zLo zHi ≤ 1000000 := by
    dsimp [polarPlacedDz]
    exact max_le hdzLeftHi hdzRightHi

  have hlowSumLo : -1000000 ≤ lowerLo+upperLo := by omega
  have hlowSumHi : lowerLo+upperLo ≤ 1000000 := by omega
  have hhighSumLo : -1000000 ≤ lowerHi+upperHi := by omega
  have hhighSumHi : lowerHi+upperHi ≤ 1000000 := by omega
  have hlowAbs : |lowerLo+upperLo| ≤ 1000000 :=
    abs_le.mpr ⟨hlowSumLo,hlowSumHi⟩
  have hhighAbs : |lowerHi+upperHi| ≤ 1000000 :=
    abs_le.mpr ⟨hhighSumLo,hhighSumHi⟩
  have hmaxAbs : max |lowerLo+upperLo| |lowerHi+upperHi| ≤ 1000000 :=
    max_le hlowAbs hhighAbs
  have hmaxAbsLo : 0 ≤ max |lowerLo+upperLo| |lowerHi+upperHi| := by positivity
  have hdyRound := polar_cxx_half_rounding_bounds
    (max |lowerLo+upperLo| |lowerHi+upperHi|) hmaxAbsLo hmaxAbs
  have hdyLo : 0 ≤ polarPlacedWitnessDy lowerLo lowerHi upperLo upperHi := by
    simpa [polarPlacedWitnessDy] using hdyRound.2.2.1
  have hdyHi : polarPlacedWitnessDy lowerLo lowerHi upperLo upperHi ≤ 1000000 := by
    simpa [polarPlacedWitnessDy] using
      hdyRound.2.2.2.trans (by norm_num : (500000 : ℤ) ≤ 1000000)

  have hspanLo : 0 ≤ upperHi-lowerLo := by omega
  have hspanHi : upperHi-lowerLo ≤ 6000000 := by omega
  exact ⟨hdxLo,hdxHi,hdzLo,hdzHi,hdyLo,hdyHi,hspanLo,hspanHi⟩

/-- The source-specific witness ranges imply the four safe integer-root
arguments required by `polar_placed_wall_sqrt_inputs_safe`. -/
theorem polar_placed_wall_sqrt_inputs_safe_of_geometry
    (xLo xHi zLo zHi lowerLo lowerHi upperLo upperHi : ℤ)
    (hxLo : 0 ≤ xLo) (hxOrd : xLo ≤ xHi) (hxHi : xHi ≤ 1000000)
    (hzLo : 0 ≤ zLo) (hzOrd : zLo ≤ zHi) (hzHi : zHi ≤ 1000000)
    (hlLo : -3000000 ≤ lowerLo) (hlOrd : lowerLo ≤ lowerHi)
    (hlHi : lowerHi ≤ -2000000)
    (huLo : 2000000 ≤ upperLo) (huOrd : upperLo ≤ upperHi)
    (huHi : upperHi ≤ 3000000) :
    polarPlacedDx xLo xHi ^ 2+polarPlacedDz zLo zHi ^ 2 < 2^62 ∧
    polarPlacedDx xLo xHi ^ 2+polarPlacedDz zLo zHi ^ 2+
      1000000^2/4 < 2^62 ∧
    polarPlacedDx xLo xHi ^ 2+polarPlacedDz zLo zHi ^ 2+
      polarPlacedWitnessDy lowerLo lowerHi upperLo upperHi ^ 2 < 2^62 ∧
    polarPlacedWitnessSpan lowerLo upperHi ^ 2+2*1000000^2 < 2^62 := by
  rcases polar_placed_wall_geometry_ranges xLo xHi zLo zHi lowerLo lowerHi upperLo upperHi
      hxLo hxOrd hxHi hzLo hzOrd hzHi hlLo hlOrd hlHi huLo huOrd huHi with
    ⟨hdxLo,hdxHi,hdzLo,hdzHi,hdyLo,hdyHi,hspanLo,hspanHi⟩
  exact polar_placed_wall_sqrt_inputs_safe _ _ _ _
    (by omega) hdxHi (by omega) hdzHi hdyLo hdyHi hspanLo hspanHi

/-- If the four witness-coordinate updates succeed from their initialized
intervals, then every integer square-root input in `placed_wall_sphere` is
below the exactness threshold. The z updates may alternate direct clips and
the complementary `dz` clip used by the C++ routine. -/
theorem polar_placed_wall_sqrt_inputs_safe_of_updates
    (xCandidates lowerHeightCandidates upperHeightCandidates : List PolarCxxInterval)
    (zUpdates : List PolarCxxUnitUpdate)
    (xResult zResult lowerHeightResult upperHeightResult : PolarCxxInterval)
    (hxChain : polarCxxIntersectAll ⟨0,1000000⟩ xCandidates = some xResult)
    (hzChain : polarCxxApplyUnitUpdates ⟨0,1000000⟩ zUpdates = some zResult)
    (hlChain : polarCxxIntersectAll ⟨-3000000,-2000000⟩
      lowerHeightCandidates = some lowerHeightResult)
    (huChain : polarCxxIntersectAll ⟨2000000,3000000⟩
      upperHeightCandidates = some upperHeightResult) :
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2 < 2^62 ∧
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+1000000^2/4 < 2^62 ∧
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+
        polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
          upperHeightResult.lo upperHeightResult.hi ^ 2 < 2^62 ∧
    polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi ^ 2+
        2*1000000^2 < 2^62 := by
  have hx := polar_cxx_unit_intersection_chain_preserves
    ⟨0,1000000⟩ xCandidates xResult (by norm_num) (by norm_num) (by norm_num) hxChain
  have hz := polar_cxx_unit_updates_preserve
    ⟨0,1000000⟩ zUpdates zResult ⟨by norm_num,by norm_num,by norm_num⟩ hzChain
  have hl := polar_cxx_intersection_chain_refines
    ⟨-3000000,-2000000⟩ ⟨-3000000,-2000000⟩ lowerHeightCandidates lowerHeightResult
    (by norm_num) (by norm_num) (by norm_num) hlChain
  have hu := polar_cxx_intersection_chain_refines
    ⟨2000000,3000000⟩ ⟨2000000,3000000⟩ upperHeightCandidates upperHeightResult
    (by norm_num) (by norm_num) (by norm_num) huChain
  exact polar_placed_wall_sqrt_inputs_safe_of_geometry
    xResult.lo xResult.hi zResult.lo zResult.hi
    lowerHeightResult.lo lowerHeightResult.hi upperHeightResult.lo upperHeightResult.hi
    hx.1 hx.2.1 hx.2.2 hz.1 hz.2.1 hz.2.2
    hl.1 hl.2.1 hl.2.2 hu.1 hu.2.1 hu.2.2

/-- The concrete two-row, two-sweep `placed_wall_sphere` interval program
keeps all four radicands below the C++ square-root limit. -/
theorem polar_placed_wall_sqrt_inputs_safe_of_cxx_pass
    (row0 row1 : PolarCxxWitnessRow) (xAtThree zAtThree : PolarCxxInterval)
    (output : PolarCxxWitnessState)
    (hpass : polarCxxPlacedWitnessPass row0 row1 xAtThree zAtThree output) :
    polarPlacedDx output.upperX.lo output.upperX.hi ^ 2+
        polarPlacedDz output.lowerZ.lo output.lowerZ.hi ^ 2 < 2^62 ∧
    polarPlacedDx output.upperX.lo output.upperX.hi ^ 2+
        polarPlacedDz output.lowerZ.lo output.lowerZ.hi ^ 2+1000000^2/4 < 2^62 ∧
    polarPlacedDx output.upperX.lo output.upperX.hi ^ 2+
        polarPlacedDz output.lowerZ.lo output.lowerZ.hi ^ 2+
        polarPlacedWitnessDy output.lowerHeight.lo output.lowerHeight.hi
          output.upperHeight.lo output.upperHeight.hi ^ 2 < 2^62 ∧
    polarPlacedWitnessSpan output.lowerHeight.lo output.upperHeight.hi ^ 2+
        2*1000000^2 < 2^62 := by
  have hranges := polar_cxx_placed_witness_pass_preserves_ranges
    row0 row1 xAtThree zAtThree output hpass
  exact polar_placed_wall_sqrt_inputs_safe_of_geometry
    output.upperX.lo output.upperX.hi output.lowerZ.lo output.lowerZ.hi
    output.lowerHeight.lo output.lowerHeight.hi output.upperHeight.lo output.upperHeight.hi
    hranges.upperXLo hranges.upperXOrd hranges.upperXHi
    hranges.lowerZLo hranges.lowerZOrd hranges.lowerZHi
    hranges.lowerHeightLo hranges.lowerHeightOrd hranges.lowerHeightHi
    hranges.upperHeightLo hranges.upperHeightOrd hranges.upperHeightHi

def polarCxxPlacedWallSqrtFloorsExact (output : PolarCxxWitnessState) : Prop :=
  let dx := polarPlacedDx output.upperX.lo output.upperX.hi
  let dz := polarPlacedDz output.lowerZ.lo output.lowerZ.hi
  let dy := polarPlacedWitnessDy output.lowerHeight.lo output.lowerHeight.hi
    output.upperHeight.lo output.upperHeight.hi
  let span := polarPlacedWitnessSpan output.lowerHeight.lo output.upperHeight.hi
  polarCxxIntegerSqrtFloorSpec (dx^2+dz^2) ∧
    polarCxxIntegerSqrtFloorSpec (dx^2+dz^2+1000000^2/4) ∧
    polarCxxIntegerSqrtFloorSpec (dx^2+dz^2+dy^2) ∧
    polarCxxIntegerSqrtFloorSpec (span^2+2*1000000^2)

/-- End-to-end checked exactness of all four `integer_sqrt` calls in the
concrete two-row, two-sweep placement witness routine. -/
theorem polar_placed_wall_sqrt_calls_exact_of_cxx_pass
    (row0 row1 : PolarCxxWitnessRow) (xAtThree zAtThree : PolarCxxInterval)
    (output : PolarCxxWitnessState)
    (hpass : polarCxxPlacedWitnessPass row0 row1 xAtThree zAtThree output) :
    polarCxxPlacedWallSqrtFloorsExact output := by
  have hsafe := polar_placed_wall_sqrt_inputs_safe_of_cxx_pass
    row0 row1 xAtThree zAtThree output hpass
  let dx := polarPlacedDx output.upperX.lo output.upperX.hi
  let dz := polarPlacedDz output.lowerZ.lo output.lowerZ.hi
  let dy := polarPlacedWitnessDy output.lowerHeight.lo output.lowerHeight.hi
    output.upperHeight.lo output.upperHeight.hi
  let span := polarPlacedWitnessSpan output.lowerHeight.lo output.upperHeight.hi
  have h1 := polar_cxx_integer_sqrt_floor_exact (dx^2+dz^2)
    (by positivity) hsafe.1
  have h2 := polar_cxx_integer_sqrt_floor_exact
    (dx^2+dz^2+1000000^2/4) (by positivity) hsafe.2.1
  have h3 := polar_cxx_integer_sqrt_floor_exact (dx^2+dz^2+dy^2)
    (by positivity) hsafe.2.2.1
  have h4 := polar_cxx_integer_sqrt_floor_exact (span^2+2*1000000^2)
    (by positivity) hsafe.2.2.2
  dsimp [polarCxxPlacedWallSqrtFloorsExact]
  exact ⟨h1,h2,h3,h4⟩

/-- The radicand bounds obtained from the witness updates make all four C++
integer square roots exact floors, not merely safe-to-evaluate calls. -/
theorem polar_placed_wall_sqrt_calls_exact_of_safe_metrics
    (dx dz dy span : ℤ)
    (hsafe : dx^2+dz^2 < 2^62 ∧
      dx^2+dz^2+1000000^2/4 < 2^62 ∧
      dx^2+dz^2+dy^2 < 2^62 ∧
      span^2+2*1000000^2 < 2^62) :
    polarCxxIntegerSqrt (dx^2+dz^2)^2 ≤ dx^2+dz^2 ∧
      dx^2+dz^2 < (polarCxxIntegerSqrt (dx^2+dz^2)+1)^2 ∧
    polarCxxIntegerSqrt (dx^2+dz^2+1000000^2/4)^2 ≤
      dx^2+dz^2+1000000^2/4 ∧
      dx^2+dz^2+1000000^2/4 <
        (polarCxxIntegerSqrt (dx^2+dz^2+1000000^2/4)+1)^2 ∧
    polarCxxIntegerSqrt (dx^2+dz^2+dy^2)^2 ≤ dx^2+dz^2+dy^2 ∧
      dx^2+dz^2+dy^2 < (polarCxxIntegerSqrt (dx^2+dz^2+dy^2)+1)^2 ∧
    polarCxxIntegerSqrt (span^2+2*1000000^2)^2 ≤ span^2+2*1000000^2 ∧
      span^2+2*1000000^2 <
        (polarCxxIntegerSqrt (span^2+2*1000000^2)+1)^2 := by
  have hfirst := polar_cxx_integer_sqrt_floor_exact (dx^2+dz^2)
    (by positivity) hsafe.1
  have hsecond := polar_cxx_integer_sqrt_floor_exact
    (dx^2+dz^2+1000000^2/4) (by positivity) hsafe.2.1
  have hthird := polar_cxx_integer_sqrt_floor_exact (dx^2+dz^2+dy^2)
    (by positivity) hsafe.2.2.1
  have hfourth := polar_cxx_integer_sqrt_floor_exact
    (span^2+2*1000000^2) (by positivity) hsafe.2.2.2
  exact ⟨hfirst.1,hfirst.2,hsecond.1,hsecond.2,
    hthird.1,hthird.2,hfourth.1,hfourth.2⟩

/-- End-to-end Lean certificate for the integer square roots used by
`placed_wall_sphere`, assuming only successful interval updates from the
routine's initialized witness ranges. -/
theorem polar_placed_wall_sqrt_calls_exact_of_updates
    (xCandidates lowerHeightCandidates upperHeightCandidates : List PolarCxxInterval)
    (zUpdates : List PolarCxxUnitUpdate)
    (xResult zResult lowerHeightResult upperHeightResult : PolarCxxInterval)
    (hxChain : polarCxxIntersectAll ⟨0,1000000⟩ xCandidates = some xResult)
    (hzChain : polarCxxApplyUnitUpdates ⟨0,1000000⟩ zUpdates = some zResult)
    (hlChain : polarCxxIntersectAll ⟨-3000000,-2000000⟩
      lowerHeightCandidates = some lowerHeightResult)
    (huChain : polarCxxIntersectAll ⟨2000000,3000000⟩
      upperHeightCandidates = some upperHeightResult) :
    polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2)^2 ≤
      polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2 ∧
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2 <
      (polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2)+1)^2 ∧
    polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2+1000000^2/4)^2 ≤
      polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+1000000^2/4 ∧
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+1000000^2/4 <
      (polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2+1000000^2/4)+1)^2 ∧
    polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2+
          polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
            upperHeightResult.lo upperHeightResult.hi ^ 2)^2 ≤
      polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+
        polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
          upperHeightResult.lo upperHeightResult.hi ^ 2 ∧
    polarPlacedDx xResult.lo xResult.hi ^ 2+
        polarPlacedDz zResult.lo zResult.hi ^ 2+
        polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
          upperHeightResult.lo upperHeightResult.hi ^ 2 <
      (polarCxxIntegerSqrt
        (polarPlacedDx xResult.lo xResult.hi ^ 2+
          polarPlacedDz zResult.lo zResult.hi ^ 2+
          polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
            upperHeightResult.lo upperHeightResult.hi ^ 2)+1)^2 ∧
    polarCxxIntegerSqrt
        (polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi ^ 2+
          2*1000000^2)^2 ≤
      polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi ^ 2+
        2*1000000^2 ∧
    polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi ^ 2+
        2*1000000^2 <
      (polarCxxIntegerSqrt
        (polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi ^ 2+
          2*1000000^2)+1)^2 := by
  have hsafe := polar_placed_wall_sqrt_inputs_safe_of_updates
    xCandidates lowerHeightCandidates upperHeightCandidates zUpdates
    xResult zResult lowerHeightResult upperHeightResult
    hxChain hzChain hlChain huChain
  exact polar_placed_wall_sqrt_calls_exact_of_safe_metrics
    (polarPlacedDx xResult.lo xResult.hi)
    (polarPlacedDz zResult.lo zResult.hi)
    (polarPlacedWitnessDy lowerHeightResult.lo lowerHeightResult.hi
      upperHeightResult.lo upperHeightResult.hi)
    (polarPlacedWitnessSpan lowerHeightResult.lo upperHeightResult.hi)
    hsafe

theorem polar_scaled_interval_add_sound
    {aLo aHi bLo bHi : ℤ} {x y : ℝ}
    (hax : (aLo : ℝ)/1000000 ≤ x) (hxa : x ≤ (aHi : ℝ)/1000000)
    (hby : (bLo : ℝ)/1000000 ≤ y) (hyb : y ≤ (bHi : ℝ)/1000000) :
    ((aLo+bLo : ℤ) : ℝ)/1000000 ≤ x+y ∧
      x+y ≤ ((aHi+bHi : ℤ) : ℝ)/1000000 := by
  rw [Int.cast_add, Int.cast_add]
  constructor <;> linarith

theorem polar_scaled_interval_neg_sound
    {lo hi : ℤ} {x : ℝ}
    (hlo : (lo : ℝ)/1000000 ≤ x) (hhi : x ≤ (hi : ℝ)/1000000) :
    ((-hi : ℤ) : ℝ)/1000000 ≤ -x ∧ -x ≤ ((-lo : ℤ) : ℝ)/1000000 := by
  rw [Int.cast_neg, Int.cast_neg]
  constructor <;> linarith

theorem polar_scaled_interval_sub_sound
    {aLo aHi bLo bHi : ℤ} {x y : ℝ}
    (hax : (aLo : ℝ)/1000000 ≤ x) (hxa : x ≤ (aHi : ℝ)/1000000)
    (hby : (bLo : ℝ)/1000000 ≤ y) (hyb : y ≤ (bHi : ℝ)/1000000) :
    ((aLo-bHi : ℤ) : ℝ)/1000000 ≤ x-y ∧
      x-y ≤ ((aHi-bLo : ℤ) : ℝ)/1000000 := by
  rw [Int.cast_sub, Int.cast_sub]
  constructor <;> linarith

theorem polar_scaled_int_product (a b : ℤ) :
    ((a : ℝ)/1000000)*((b : ℝ)/1000000) =
      ((a*b : ℝ)/(1000000^2)) := by
  field_simp

/-- The exact-real soundness statement for the C++ endpoint-product rule,
including its signed directed-rounding step. Machine-integer overflow bounds
for a particular call are separate obligations. -/
theorem polar_scaled_interval_multiplication_sound
    {aLo aHi bLo bHi : ℤ} {x y : ℝ}
    (hax : (aLo : ℝ)/1000000 ≤ x) (hxa : x ≤ (aHi : ℝ)/1000000)
    (hby : (bLo : ℝ)/1000000 ≤ y) (hyb : y ≤ (bHi : ℝ)/1000000) :
    (polarCxxDown (min (min (aLo*bLo) (aLo*bHi))
      (min (aHi*bLo) (aHi*bHi)) : ℤ) 1000000 : ℝ)/1000000 ≤ x*y ∧
    x*y ≤ (polarCxxUp (max (max (aLo*bLo) (aLo*bHi))
      (max (aHi*bLo) (aHi*bHi)) : ℤ) 1000000 : ℝ)/1000000 := by
  let lo : ℤ := min (min (aLo*bLo) (aLo*bHi)) (min (aHi*bLo) (aHi*bHi))
  let hi : ℤ := max (max (aLo*bLo) (aLo*bHi)) (max (aHi*bLo) (aHi*bHi))
  have hab : (aLo : ℝ)/1000000 ≤ (aHi : ℝ)/1000000 := hax.trans hxa
  have hcd : (bLo : ℝ)/1000000 ≤ (bHi : ℝ)/1000000 := hby.trans hyb
  have hcorners := polar_interval_product_corners hab hcd hax hxa hby hyb
  have hlo00 : (lo : ℝ)/(1000000^2) ≤
      ((aLo : ℝ)/1000000)*((bLo : ℝ)/1000000) := by
    rw [polar_scaled_int_product]
    have h : lo ≤ aLo*bLo := by
      dsimp [lo]
      exact (min_le_left _ _).trans (min_le_left _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hlo01 : (lo : ℝ)/(1000000^2) ≤
      ((aLo : ℝ)/1000000)*((bHi : ℝ)/1000000) := by
    rw [polar_scaled_int_product]
    have h : lo ≤ aLo*bHi := by
      dsimp [lo]
      exact (min_le_left _ _).trans (min_le_right _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hlo10 : (lo : ℝ)/(1000000^2) ≤
      ((aHi : ℝ)/1000000)*((bLo : ℝ)/1000000) := by
    rw [polar_scaled_int_product]
    have h : lo ≤ aHi*bLo := by
      dsimp [lo]
      exact (min_le_right _ _).trans (min_le_left _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hlo11 : (lo : ℝ)/(1000000^2) ≤
      ((aHi : ℝ)/1000000)*((bHi : ℝ)/1000000) := by
    rw [polar_scaled_int_product]
    have h : lo ≤ aHi*bHi := by
      dsimp [lo]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hhi00 : ((aLo : ℝ)/1000000)*((bLo : ℝ)/1000000) ≤
      (hi : ℝ)/(1000000^2) := by
    rw [polar_scaled_int_product]
    have h : aLo*bLo ≤ hi := by
      dsimp [hi]
      exact (le_max_left _ _).trans (le_max_left _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hhi01 : ((aLo : ℝ)/1000000)*((bHi : ℝ)/1000000) ≤
      (hi : ℝ)/(1000000^2) := by
    rw [polar_scaled_int_product]
    have h : aLo*bHi ≤ hi := by
      dsimp [hi]
      exact (le_max_right _ _).trans (le_max_left _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hhi10 : ((aHi : ℝ)/1000000)*((bLo : ℝ)/1000000) ≤
      (hi : ℝ)/(1000000^2) := by
    rw [polar_scaled_int_product]
    have h : aHi*bLo ≤ hi := by
      dsimp [hi]
      exact (le_max_left _ _).trans (le_max_right _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hhi11 : ((aHi : ℝ)/1000000)*((bHi : ℝ)/1000000) ≤
      (hi : ℝ)/(1000000^2) := by
    rw [polar_scaled_int_product]
    have h : aHi*bHi ≤ hi := by
      dsimp [hi]
      exact (le_max_right _ _).trans (le_max_right _ _)
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (sq_nonneg (1000000 : ℝ))
  have hloCorners : (lo : ℝ)/(1000000^2) ≤
      min (min (((aLo : ℝ)/1000000)*((bLo : ℝ)/1000000))
        (((aLo : ℝ)/1000000)*((bHi : ℝ)/1000000)))
        (min (((aHi : ℝ)/1000000)*((bLo : ℝ)/1000000))
          (((aHi : ℝ)/1000000)*((bHi : ℝ)/1000000))) :=
    le_min (le_min hlo00 hlo01) (le_min hlo10 hlo11)
  have hhiCorners :
      max (max (((aLo : ℝ)/1000000)*((bLo : ℝ)/1000000))
        (((aLo : ℝ)/1000000)*((bHi : ℝ)/1000000)))
        (max (((aHi : ℝ)/1000000)*((bLo : ℝ)/1000000))
          (((aHi : ℝ)/1000000)*((bHi : ℝ)/1000000))) ≤ (hi : ℝ)/(1000000^2) :=
    max_le (max_le hhi00 hhi01) (max_le hhi10 hhi11)
  have hproductBounds : (lo : ℝ)/(1000000^2) ≤ x*y ∧
      x*y ≤ (hi : ℝ)/(1000000^2) :=
    ⟨hloCorners.trans hcorners.1, hcorners.2.trans hhiCorners⟩
  have hdownInt : (1000000 : ℤ)*polarCxxDown lo 1000000 ≤ lo :=
    polar_cxx_down_lower_all lo 1000000 (by norm_num)
  have hdownReal : (1000000 : ℝ)*(polarCxxDown lo 1000000 : ℝ) ≤ (lo : ℝ) :=
    by exact_mod_cast hdownInt
  have hupInt : hi ≤ (1000000 : ℤ)*polarCxxUp hi 1000000 :=
    polar_cxx_up_upper_all hi 1000000 (by norm_num)
  have hupReal : (hi : ℝ) ≤ (1000000 : ℝ)*(polarCxxUp hi 1000000 : ℝ) :=
    by exact_mod_cast hupInt
  have hdown : (polarCxxDown lo 1000000 : ℝ)/1000000 ≤
      (lo : ℝ)/(1000000^2) := by
    calc
      (polarCxxDown lo 1000000 : ℝ)/1000000 =
          ((1000000 : ℝ)*(polarCxxDown lo 1000000 : ℝ))/(1000000^2) := by
        field_simp
      _ ≤ (lo : ℝ)/(1000000^2) :=
        div_le_div_of_nonneg_right hdownReal (sq_nonneg (1000000 : ℝ))
  have hup : (hi : ℝ)/(1000000^2) ≤
      (polarCxxUp hi 1000000 : ℝ)/1000000 := by
    calc
      (hi : ℝ)/(1000000^2) ≤
          ((1000000 : ℝ)*(polarCxxUp hi 1000000 : ℝ))/(1000000^2) :=
        div_le_div_of_nonneg_right hupReal (sq_nonneg (1000000 : ℝ))
      _ = (polarCxxUp hi 1000000 : ℝ)/1000000 := by
        field_simp
  constructor
  · exact hdown.trans hproductBounds.1
  · exact hproductBounds.2.trans hup

/-- Products of signed-64-bit endpoint magnitudes fit in signed 128-bit
intermediates, including the absolute value of the minimum signed-64-bit value. -/
theorem int64_endpoint_product_fits_wide {a b : ℤ}
    (haLo : -(2 : ℤ)^63 ≤ a) (haHi : a ≤ (2 : ℤ)^63)
    (hbLo : -(2 : ℤ)^63 ≤ b) (hbHi : b ≤ (2 : ℤ)^63) :
    -(2 : ℤ)^126 ≤ a*b ∧ a*b ≤ (2 : ℤ)^126 := by
  have haAbs : |a| ≤ (2 : ℤ)^63 := abs_le.mpr ⟨haLo,haHi⟩
  have hbAbs : |b| ≤ (2 : ℤ)^63 := abs_le.mpr ⟨hbLo,hbHi⟩
  have hprod : |a*b| ≤ (2 : ℤ)^126 := by
    calc
      |a*b| = |a| * |b| := abs_mul a b
      _ ≤ (2 : ℤ)^63*(2 : ℤ)^63 :=
        mul_le_mul haAbs hbAbs (abs_nonneg b) (by positivity)
      _ = (2 : ℤ)^126 := by ring
  exact abs_le.mp hprod

/-- The reciprocal interval generated by the C++ division operator contains
the exact reciprocal whenever the denominator interval is strictly positive. -/
theorem polar_scaled_reciprocal_sound (lo hi : ℤ) (y : ℝ)
    (hloPos : 0 < lo) (hlohi : lo ≤ hi)
    (hlo : (lo : ℝ)/1000000 ≤ y) (hhi : y ≤ (hi : ℝ)/1000000) :
    (polarCxxDown (1000000*1000000) hi : ℝ)/1000000 ≤ 1/y ∧
      1/y ≤ (polarCxxUp (1000000*1000000) lo : ℝ)/1000000 := by
  have hscale : (0 : ℝ) < 1000000 := by norm_num
  have hloPosR : (0 : ℝ) < lo := by exact_mod_cast hloPos
  have hhiPos : 0 < hi := lt_of_lt_of_le hloPos hlohi
  have hhiPosR : (0 : ℝ) < hi := by exact_mod_cast hhiPos
  have hyPos : 0 < y := (div_pos hloPosR hscale).trans_le hlo
  have hlowScale : y*1000000 ≤ (hi : ℝ) :=
    (le_div_iff₀ hscale).mp hhi
  have hhighScale : (lo : ℝ) ≤ y*1000000 :=
    (div_le_iff₀ hscale).mp hlo
  have hdownInt := polar_cxx_down_lower_all (1000000*1000000) hi hhiPos
  have hdownReal : (hi : ℝ)*(polarCxxDown (1000000*1000000) hi : ℝ) ≤
      (1000000 : ℝ)^2 := by exact_mod_cast hdownInt
  have hupInt := polar_cxx_up_upper_all (1000000*1000000) lo (by omega)
  have hupReal : (1000000 : ℝ)^2 ≤
      (lo : ℝ)*(polarCxxUp (1000000*1000000) lo : ℝ) := by exact_mod_cast hupInt
  have hroundLow : (polarCxxDown (1000000*1000000) hi : ℝ)/1000000 ≤
      (1000000 : ℝ)/(hi : ℝ) := by
    field_simp [ne_of_gt hhiPosR]
    nlinarith [hdownReal]
  have hreciprocalLow : (1000000 : ℝ)/(hi : ℝ) ≤ 1/y := by
    field_simp [ne_of_gt hhiPosR, ne_of_gt hyPos]
    nlinarith [hlowScale]
  have hreciprocalHigh : 1/y ≤ (1000000 : ℝ)/(lo : ℝ) := by
    field_simp [ne_of_gt hloPosR, ne_of_gt hyPos]
    nlinarith [hhighScale]
  have hroundHigh : (1000000 : ℝ)/(lo : ℝ) ≤
      (polarCxxUp (1000000*1000000) lo : ℝ)/1000000 := by
    field_simp [ne_of_gt hloPosR]
    nlinarith [hupReal]
  exact ⟨hroundLow.trans hreciprocalLow,
    hreciprocalHigh.trans hroundHigh⟩

/-- C++ interval division first encloses the reciprocal, then applies the
endpoint-product rule. This proves the resulting scaled interval contains
the exact quotient whenever the divisor interval is strictly positive. -/
theorem polar_scaled_interval_division_sound
    {aLo aHi bLo bHi : ℤ} {x y : ℝ}
    (hax : (aLo : ℝ)/1000000 ≤ x) (hxa : x ≤ (aHi : ℝ)/1000000)
    (hby : (bLo : ℝ)/1000000 ≤ y) (hyb : y ≤ (bHi : ℝ)/1000000)
    (hbpos : 0 < bLo) :
    (polarCxxDivLower aLo aHi bLo bHi : ℝ)/1000000 ≤ x/y ∧
      x/y ≤ (polarCxxDivUpper aLo aHi bLo bHi : ℝ)/1000000 := by
  have hb_order : bLo ≤ bHi := by
    have h := hby.trans hyb
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<1000000)).mp h
  have hrecip := polar_scaled_reciprocal_sound bLo bHi y hbpos hb_order hby hyb
  have hmul := polar_scaled_interval_multiplication_sound hax hxa hrecip.1 hrecip.2
  have hmulBounds :
      (polarCxxMulLower aLo aHi
        (polarCxxDown (1000000*1000000) bHi)
        (polarCxxUp (1000000*1000000) bLo) : ℝ)/1000000 ≤ x*(1/y) ∧
      x*(1/y) ≤ (polarCxxMulUpper aLo aHi
        (polarCxxDown (1000000*1000000) bHi)
        (polarCxxUp (1000000*1000000) bLo) : ℝ)/1000000 := by
    simpa [polarCxxMulLower, polarCxxMulUpper] using hmul
  have hdiv : x*(1/y)=x/y := by simp [div_eq_mul_inv]
  constructor
  · change (polarCxxMulLower aLo aHi
      (polarCxxDown (1000000*1000000) bHi)
      (polarCxxUp (1000000*1000000) bLo) : ℝ)/1000000 ≤ x/y
    rw [← hdiv]
    exact hmulBounds.1
  · change x/y ≤ (polarCxxMulUpper aLo aHi
      (polarCxxDown (1000000*1000000) bHi)
      (polarCxxUp (1000000*1000000) bLo) : ℝ)/1000000
    rw [← hdiv]
    exact hmulBounds.2

theorem polarCxxIntervalAdd_sound
    (a b : PolarCxxInterval) (x y : ℝ)
    (ha : polarCxxContains a x) (hb : polarCxxContains b y) :
    polarCxxContains (polarCxxIntervalAdd a b) (x+y) := by
  simpa [polarCxxContains,polarCxxIntervalAdd] using
    polar_scaled_interval_add_sound ha.1 ha.2 hb.1 hb.2

theorem polarCxxIntervalNeg_sound
    (a : PolarCxxInterval) (x : ℝ)
    (ha : polarCxxContains a x) :
    polarCxxContains (polarCxxIntervalNeg a) (-x) := by
  simpa [polarCxxContains,polarCxxIntervalNeg] using
    polar_scaled_interval_neg_sound ha.1 ha.2

theorem polarCxxIntervalSub_sound
    (a b : PolarCxxInterval) (x y : ℝ)
    (ha : polarCxxContains a x) (hb : polarCxxContains b y) :
    polarCxxContains (polarCxxIntervalSub a b) (x-y) := by
  have hsub := polar_scaled_interval_sub_sound ha.1 ha.2 hb.1 hb.2
  constructor
  · change ((a.lo-b.hi : ℤ) : ℝ)/1000000 ≤ x-y
    exact hsub.1
  · change x-y ≤ ((a.hi-b.lo : ℤ) : ℝ)/1000000
    exact hsub.2

theorem polarCxxIntervalMul_sound
    (a b : PolarCxxInterval) (x y : ℝ)
    (ha : polarCxxContains a x) (hb : polarCxxContains b y) :
    polarCxxContains (polarCxxIntervalMul a b) (x*y) := by
  simpa [polarCxxContains,polarCxxIntervalMul,polarCxxMulLower,polarCxxMulUpper] using
    polar_scaled_interval_multiplication_sound ha.1 ha.2 hb.1 hb.2

theorem polarCxxIntervalDiv_sound
    (a b : PolarCxxInterval) (x y : ℝ)
    (ha : polarCxxContains a x) (hb : polarCxxContains b y)
    (hbpos : 0 < b.lo) :
    polarCxxContains (polarCxxIntervalDiv a b) (x/y) := by
  simpa [polarCxxContains,polarCxxIntervalDiv,polarCxxDivLower,polarCxxDivUpper] using
    polar_scaled_interval_division_sound ha.1 ha.2 hb.1 hb.2 hbpos

theorem polarCxxIntervalHull_contains
    (a b : PolarCxxInterval) (value : ℝ)
    (ha : polarCxxContains a value) (hb : polarCxxContains b value) :
    polarCxxContains (polarCxxIntervalHull a b) value := by
  rw [polarCxxContains,polarCxxIntervalHull]
  constructor
  · by_cases h : a.lo≤b.lo
    · rw [min_eq_left h]
      exact ha.1
    · have h' : b.lo≤a.lo := le_of_not_ge h
      rw [min_eq_right h']
      exact hb.1
  · by_cases h : a.hi≤b.hi
    · rw [max_eq_right h]
      exact hb.2
    · have h' : b.hi≤a.hi := le_of_not_ge h
      rw [max_eq_left h']
      exact ha.2

theorem polarCxxIntervalHull_contains_left
    (a b : PolarCxxInterval) (value : ℝ)
    (ha : polarCxxContains a value) :
    polarCxxContains (polarCxxIntervalHull a b) value := by
  rw [polarCxxContains,polarCxxIntervalHull]
  constructor
  · by_cases h : a.lo≤b.lo
    · rw [min_eq_left h]
      exact ha.1
    · have h' : b.lo≤a.lo := le_of_not_ge h
      rw [min_eq_right h']
      have hreal : (b.lo:ℝ)/1000000≤(a.lo:ℝ)/1000000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
      exact hreal.trans ha.1
  · by_cases h : a.hi≤b.hi
    · rw [max_eq_right h]
      have hreal : (a.hi:ℝ)/1000000≤(b.hi:ℝ)/1000000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      exact ha.2.trans hreal
    · have h' : b.hi≤a.hi := le_of_not_ge h
      rw [max_eq_left h']
      exact ha.2

theorem polarCxxIntervalHull_contains_right
    (a b : PolarCxxInterval) (value : ℝ)
    (hb : polarCxxContains b value) :
    polarCxxContains (polarCxxIntervalHull a b) value := by
  rw [polarCxxContains,polarCxxIntervalHull]
  constructor
  · by_cases h : a.lo≤b.lo
    · rw [min_eq_left h]
      have hreal : (a.lo:ℝ)/1000000≤(b.lo:ℝ)/1000000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
      exact hreal.trans hb.1
    · have h' : b.lo≤a.lo := le_of_not_ge h
      rw [min_eq_right h']
      exact hb.1
  · by_cases h : a.hi≤b.hi
    · rw [max_eq_right h]
      exact hb.2
    · have h' : b.hi≤a.hi := le_of_not_ge h
      rw [max_eq_left h']
      have hreal : (b.hi:ℝ)/1000000≤(a.hi:ℝ)/1000000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)
      exact hb.2.trans hreal

theorem polarCxxIntervalHullFrom_contains
    (initial : PolarCxxInterval) (rest : List PolarCxxInterval) (value : ℝ)
    (hinitial : polarCxxContains initial value)
    (hrest : ∀ interval ∈ rest, polarCxxContains interval value) :
    polarCxxContains (polarCxxIntervalHullFrom initial rest) value := by
  induction rest generalizing initial with
  | nil => exact hinitial
  | cons next rest ih =>
      change polarCxxContains
        (polarCxxIntervalHullFrom (polarCxxIntervalHull initial next) rest) value
      have hnext := polarCxxIntervalHull_contains initial next value hinitial
        (hrest next (by simp))
      have htail : ∀ interval ∈ rest, polarCxxContains interval value := by
        intro interval hmem
        exact hrest interval (List.mem_cons_of_mem next hmem)
      exact ih (polarCxxIntervalHull initial next) hnext htail

theorem polarCxxRestrictCoordinate_retains_point
    (coordinate rest range : PolarCxxInterval) (weight : ℤ)
    (x restValue rangeValue : ℝ)
    (hcoordinate : polarCxxContains coordinate x)
    (hrest : polarCxxContains rest restValue)
    (hrange : polarCxxContains range rangeValue)
    (hconstraint : (weight:ℝ)/1000000*x+restValue=rangeValue) :
    polarCxxContains (polarCxxRestrictCoordinate coordinate rest range weight) x := by
  let rawValue := polarCxxIntervalSub range rest
  have hraw := polarCxxIntervalSub_sound range rest rangeValue restValue hrange hrest
  by_cases hzero : weight=0
  · simp [polarCxxRestrictCoordinate,hzero]
    exact hcoordinate
  · by_cases hpositive : 0<weight
    · have hweightReal : (0:ℝ)<weight := by exact_mod_cast hpositive
      have hlinear : (weight:ℝ)/1000000*x=rangeValue-restValue := by linarith
      have hquotient : x=(rangeValue-restValue)*1000000/(weight:ℝ) := by
        field_simp [ne_of_gt hweightReal]
        nlinarith [hlinear]
      have hrestricted := polarCxxRestrictPositive_retains_point
        coordinate rawValue weight x (rangeValue-restValue) hpositive
        hcoordinate hraw hquotient
      simpa [polarCxxRestrictCoordinate,rawValue,hzero,not_lt_of_gt hpositive]
        using hrestricted
    · have hnegative : weight<0 := by omega
      have hpositiveWeight : 0 < -weight := by omega
      have hweightReal : (0:ℝ)< -weight := by exact_mod_cast hpositiveWeight
      have hrawNeg := polarCxxIntervalNeg_sound rawValue
        (rangeValue-restValue) hraw
      have hrawNeg' : polarCxxContains (polarCxxIntervalNeg rawValue)
          (restValue-rangeValue) := by
        simpa [sub_eq_add_neg] using hrawNeg
      have hlinear : ((-weight:ℤ):ℝ)/1000000*x=restValue-rangeValue := by
        push_cast
        nlinarith [hconstraint]
      have hquotient : x=(restValue-rangeValue)*1000000/(-weight:ℝ) := by
        field_simp [ne_of_gt hweightReal]
        nlinarith [hlinear]
      have hrestricted := polarCxxRestrictPositive_retains_point
        coordinate (polarCxxIntervalNeg rawValue) (-weight) x
        (restValue-rangeValue) hpositiveWeight hcoordinate hrawNeg' hquotient
      simpa [polarCxxRestrictCoordinate,rawValue,hzero,hnegative]
        using hrestricted

theorem polarCxxRestrictPlacementStrip_retains_point
    (box : PolarCxxPlacementBox) (strip : PolarCxxPlacementStrip)
    (crossing level : ℝ)
    (hboxCrossing : polarCxxContains box.crossing crossing)
    (hboxLevel : polarCxxContains box.level level)
    (hcrossingWeight : strip.crossingWeight.hi=strip.crossingWeight.lo)
    (hlevelWeight : strip.levelWeight.hi=strip.levelWeight.lo)
    (hstrip : polarCxxContains strip.range
      ((strip.crossingWeight.lo:ℝ)/1000000*crossing+
        (strip.levelWeight.lo:ℝ)/1000000*level)) :
    polarCxxContains
        (polarCxxRestrictPlacementStrip box strip).crossing crossing ∧
      polarCxxContains
        (polarCxxRestrictPlacementStrip box strip).level level := by
  let crossingWeightReal := (strip.crossingWeight.lo:ℝ)/1000000
  let levelWeightReal := (strip.levelWeight.lo:ℝ)/1000000
  have hcrossWeight : polarCxxContains strip.crossingWeight crossingWeightReal := by
    simp [polarCxxContains,crossingWeightReal,hcrossingWeight]
  have hlevelWeightInterval : polarCxxContains strip.levelWeight levelWeightReal := by
    simp [polarCxxContains,levelWeightReal,hlevelWeight]
  have hrestCrossing := polarCxxIntervalMul_sound
    strip.levelWeight box.level levelWeightReal level hlevelWeightInterval hboxLevel
  let supportValue := crossingWeightReal*crossing+levelWeightReal*level
  have hcrossingConstraint : crossingWeightReal*crossing+
      levelWeightReal*level=supportValue := by rfl
  have hcrossingUpdated := polarCxxRestrictCoordinate_retains_point
    box.crossing (polarCxxIntervalMul strip.levelWeight box.level) strip.range
    strip.crossingWeight.lo crossing
    (levelWeightReal*level) supportValue hboxCrossing hrestCrossing hstrip
    hcrossingConstraint
  have hrestLevel := polarCxxIntervalMul_sound
    strip.crossingWeight
    (polarCxxRestrictCoordinate box.crossing
      (polarCxxIntervalMul strip.levelWeight box.level)
      strip.range strip.crossingWeight.lo)
    crossingWeightReal crossing hcrossWeight hcrossingUpdated
  have hlevelConstraint : levelWeightReal*level+
      crossingWeightReal*crossing=supportValue := by
    dsimp [supportValue]
    ring
  have hlevelUpdated := polarCxxRestrictCoordinate_retains_point
    box.level
    (polarCxxIntervalMul strip.crossingWeight
      (polarCxxRestrictCoordinate box.crossing
        (polarCxxIntervalMul strip.levelWeight box.level)
        strip.range strip.crossingWeight.lo))
    strip.range strip.levelWeight.lo level (crossingWeightReal*crossing)
    supportValue hboxLevel hrestLevel hstrip hlevelConstraint
  simpa [polarCxxRestrictPlacementStrip] using
    ⟨hcrossingUpdated,hlevelUpdated⟩

theorem polarCxxRestrictPlacementSupport_retains_point
    (box : PolarCxxPlacementBox) (weight supportLo supportHi : ℤ)
    (crossing level : ℝ) (hweight : 0 < weight)
    (hcrossing : polarCxxContains box.crossing crossing)
    (hlevel : polarCxxContains box.level level)
    (hsupportLo : (supportLo:ℝ)/1000000 ≤ crossing+(weight:ℝ)/2*level)
    (hsupportHi : crossing+(weight:ℝ)/2*level ≤ (supportHi:ℝ)/1000000) :
    polarCxxContains
        (polarCxxRestrictPlacementSupport box weight supportLo supportHi).crossing crossing ∧
      polarCxxContains
        (polarCxxRestrictPlacementSupport box weight supportLo supportHi).level level := by
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hweightReal : (0:ℝ)<weight := by exact_mod_cast hweight
  have hweightNonneg : 0≤(weight:ℝ) := hweightReal.le
  have hcrossLo := (div_le_iff₀ hscale).mp hcrossing.1
  have hcrossHi := (le_div_iff₀ hscale).mp hcrossing.2
  have hlevelLo := (div_le_iff₀ hscale).mp hlevel.1
  have hlevelHi := (le_div_iff₀ hscale).mp hlevel.2
  have hsupportLo2 : 2*(supportLo:ℝ)/1000000 ≤
      2*crossing+(weight:ℝ)*level := by nlinarith [hsupportLo]
  have hsupportHi2 : 2*crossing+(weight:ℝ)*level ≤
      2*(supportHi:ℝ)/1000000 := by nlinarith [hsupportHi]

  have hlevelUpperWeighted := mul_le_mul_of_nonneg_left hlevelHi hweightNonneg
  have hcrossLowerNumerator :
      (2*(supportLo:ℝ)-(weight:ℝ)*(box.level.hi:ℝ))/1000000 ≤ 2*crossing := by
    rw [sub_div]
    nlinarith [hsupportLo2,hlevelUpperWeighted]
  have hcrossLowerQuotient :
      ((2*supportLo-weight*box.level.hi:ℤ):ℝ)/(2*1000000) ≤ crossing := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2*1000000)).2
    push_cast
    nlinarith [hcrossLowerNumerator]
  have hcrossLowerRounded := polar_cxx_down_scaled_quotient_lower
    (2*supportLo-weight*box.level.hi) 2 (by norm_num)
  have hcrossLower :
      (polarCxxDown (2*supportLo-weight*box.level.hi) 2 : ℝ)/1000000 ≤ crossing :=
    hcrossLowerRounded.trans hcrossLowerQuotient

  have hlevelLowerWeighted := mul_le_mul_of_nonneg_left hlevelLo hweightNonneg
  have hcrossUpperNumerator :
      2*crossing ≤ (2*(supportHi:ℝ)-(weight:ℝ)*(box.level.lo:ℝ))/1000000 := by
    rw [sub_div]
    nlinarith [hsupportHi2,hlevelLowerWeighted]
  have hcrossUpperQuotient : crossing ≤
      ((2*supportHi-weight*box.level.lo:ℤ):ℝ)/(2*1000000) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2*1000000)).2
    push_cast
    nlinarith [hcrossUpperNumerator]
  have hcrossUpperRounded := polar_cxx_up_scaled_quotient_upper
    (2*supportHi-weight*box.level.lo) 2 (by norm_num)
  have hcrossUpper : crossing ≤
      (polarCxxUp (2*supportHi-weight*box.level.lo) 2 : ℝ)/1000000 :=
    hcrossUpperQuotient.trans hcrossUpperRounded

  have hcrossHiWeighted := mul_le_mul_of_nonneg_left hcrossHi
    (by norm_num : (0:ℝ)≤2)
  have hlevelLowerNumerator :
      (2*(supportLo:ℝ)-2*(box.crossing.hi:ℝ))/1000000 ≤
        (weight:ℝ)*level := by
    rw [sub_div]
    nlinarith [hsupportLo2,hcrossHiWeighted]
  have hlevelLowerQuotient :
      ((2*supportLo-2*box.crossing.hi:ℤ):ℝ)/
        ((weight:ℝ)*1000000) ≤ level := by
    apply (div_le_iff₀ (mul_pos hweightReal hscale)).2
    push_cast
    nlinarith [hlevelLowerNumerator]
  have hlevelLowerRounded := polar_cxx_down_scaled_quotient_lower
    (2*supportLo-2*box.crossing.hi) weight hweight
  have hlevelLower :
      (polarCxxDown (2*supportLo-2*box.crossing.hi) weight : ℝ)/1000000 ≤ level :=
    hlevelLowerRounded.trans hlevelLowerQuotient

  have hcrossLoWeighted := mul_le_mul_of_nonneg_left hcrossLo hweightNonneg
  have hlevelUpperNumerator :
      (weight:ℝ)*level ≤
        (2*(supportHi:ℝ)-2*(box.crossing.lo:ℝ))/1000000 := by
    rw [sub_div]
    nlinarith [hsupportHi2,hcrossLoWeighted]
  have hlevelUpperQuotient : level ≤
      ((2*supportHi-2*box.crossing.lo:ℤ):ℝ)/
        ((weight:ℝ)*1000000) := by
    apply (le_div_iff₀ (mul_pos hweightReal hscale)).2
    push_cast
    nlinarith [hlevelUpperNumerator]
  have hlevelUpperRounded := polar_cxx_up_scaled_quotient_upper
    (2*supportHi-2*box.crossing.lo) weight hweight
  have hlevelUpper : level ≤
      (polarCxxUp (2*supportHi-2*box.crossing.lo) weight : ℝ)/1000000 :=
    hlevelUpperQuotient.trans hlevelUpperRounded

  constructor
  · change ((max box.crossing.lo (polarCxxDown (2*supportLo-weight*box.level.hi) 2) : ℤ) : ℝ)/1000000 ≤ crossing ∧
      crossing ≤ ((min box.crossing.hi (polarCxxUp (2*supportHi-weight*box.level.lo) 2) : ℤ) : ℝ)/1000000
    constructor
    · rw [Int.cast_max]
      exact (div_le_iff₀ hscale).2
        (max_le hcrossLo ((div_le_iff₀ hscale).mp hcrossLower))
    · rw [Int.cast_min]
      exact (le_div_iff₀ hscale).2
        (le_min hcrossHi ((le_div_iff₀ hscale).mp hcrossUpper))
  · change ((max box.level.lo (polarCxxDown (2*supportLo-2*box.crossing.hi) weight) : ℤ) : ℝ)/1000000 ≤ level ∧
      level ≤ ((min box.level.hi (polarCxxUp (2*supportHi-2*box.crossing.lo) weight) : ℤ) : ℝ)/1000000
    constructor
    · rw [Int.cast_max]
      exact (div_le_iff₀ hscale).2
        (max_le hlevelLo ((div_le_iff₀ hscale).mp hlevelLower))
    · rw [Int.cast_min]
      exact (le_div_iff₀ hscale).2
        (le_min hlevelHi ((le_div_iff₀ hscale).mp hlevelUpper))

theorem polarCxxApplyPlacementSupports_retains_point
    (box : PolarCxxPlacementBox) (supports : List PolarCxxPlacementSupport)
    (result : PolarCxxPlacementBox) (crossing level : ℝ)
    (hcrossing : polarCxxContains box.crossing crossing)
    (hlevel : polarCxxContains box.level level)
    (happly : polarCxxApplyPlacementSupports box supports = result)
    (hpointwise : ∀ support ∈ supports,
      polarCxxPlacementSupportPointwise crossing level support) :
    polarCxxContains result.crossing crossing ∧ polarCxxContains result.level level := by
  induction supports generalizing box result with
  | nil =>
      simp [polarCxxApplyPlacementSupports] at happly
      cases happly
      exact ⟨hcrossing,hlevel⟩
  | cons support rest ih =>
      simp only [polarCxxApplyPlacementSupports] at happly
      rcases hpointwise support (by simp) with ⟨hweight,hlo,hhi⟩
      have hnext := polarCxxRestrictPlacementSupport_retains_point
        box support.weight support.lo support.hi crossing level
        hweight hcrossing hlevel hlo hhi
      have hrest : ∀ item ∈ rest, polarCxxPlacementSupportPointwise crossing level item := by
        intro item hmem
        exact hpointwise item (List.mem_cons_of_mem support hmem)
      exact ih (polarCxxRestrictPlacementSupport box support.weight support.lo support.hi)
        result hnext.1 hnext.2 happly hrest

theorem polarCxxApplyPlacementStrips_retains_point
    (box : PolarCxxPlacementBox) (strips : List PolarCxxPlacementStrip)
    (result : PolarCxxPlacementBox) (crossing level : ℝ)
    (hcrossing : polarCxxContains box.crossing crossing)
    (hlevel : polarCxxContains box.level level)
    (happly : polarCxxApplyPlacementStrips box strips = result)
    (hpointwise : ∀ strip ∈ strips,
      polarCxxPlacementStripPointwise crossing level strip) :
    polarCxxContains result.crossing crossing ∧ polarCxxContains result.level level := by
  induction strips generalizing box result with
  | nil =>
      simp [polarCxxApplyPlacementStrips] at happly
      cases happly
      exact ⟨hcrossing,hlevel⟩
  | cons strip rest ih =>
      simp only [polarCxxApplyPlacementStrips] at happly
      rcases hpointwise strip (by simp) with ⟨hcSingleton,hlSingleton,hstrip⟩
      have hnext := polarCxxRestrictPlacementStrip_retains_point
        box strip crossing level hcrossing hlevel hcSingleton hlSingleton hstrip
      have hrest : ∀ item ∈ rest, polarCxxPlacementStripPointwise crossing level item := by
        intro item hmem
        exact hpointwise item (List.mem_cons_of_mem strip hmem)
      exact ih (polarCxxRestrictPlacementStrip box strip) result hnext.1 hnext.2 happly hrest

theorem polarCxxApplyPlacementPruning_retains_point
    (box : PolarCxxPlacementBox) (supports : List PolarCxxPlacementSupport)
    (strips : List PolarCxxPlacementStrip) (result : PolarCxxPlacementBox)
    (crossing level : ℝ)
    (hcrossing : polarCxxContains box.crossing crossing)
    (hlevel : polarCxxContains box.level level)
    (hprune : polarCxxApplyPlacementPruning box supports strips = result)
    (hsupports : ∀ support ∈ supports,
      polarCxxPlacementSupportPointwise crossing level support)
    (hstrips : ∀ strip ∈ strips,
      polarCxxPlacementStripPointwise crossing level strip) :
    polarCxxContains result.crossing crossing ∧ polarCxxContains result.level level := by
  have hsupportResult := polarCxxApplyPlacementSupports_retains_point
    box supports (polarCxxApplyPlacementSupports box supports) crossing level
    hcrossing hlevel rfl hsupports
  exact polarCxxApplyPlacementStrips_retains_point
    (polarCxxApplyPlacementSupports box supports) strips result crossing level
    hsupportResult.1 hsupportResult.2 (by simpa [polarCxxApplyPlacementPruning] using hprune)
    hstrips

theorem polarCxxNormalizeConstraint_sound
    (coefficient rest required : PolarCxxInterval)
    (c r q : ℝ)
    (hc : polarCxxContains coefficient c)
    (hr : polarCxxContains rest r)
    (hq : polarCxxContains required q) :
    polarCxxContains (polarCxxNormalizeConstraint coefficient rest required).1
      (polarCxxNormalizeReal coefficient c) ∧
    polarCxxContains (polarCxxNormalizeConstraint coefficient rest required).2.1
      (polarCxxNormalizeReal coefficient r) ∧
    polarCxxContains (polarCxxNormalizeConstraint coefficient rest required).2.2
      (polarCxxNormalizeReal coefficient q) := by
  by_cases hnegative : coefficient.hi < 0
  · simp [polarCxxNormalizeConstraint,polarCxxNormalizeReal,hnegative]
    exact ⟨polarCxxIntervalNeg_sound coefficient c hc,
      polarCxxIntervalNeg_sound rest r hr,
      polarCxxIntervalNeg_sound required q hq⟩
  · simp [polarCxxNormalizeConstraint,polarCxxNormalizeReal,hnegative]
    exact ⟨hc,hr,hq⟩

theorem polarCxxUnitComplement_contains
    (interval : PolarCxxInterval) (value : ℝ)
    (hvalue : polarCxxContains interval value) :
    polarCxxContains (polarCxxUnitComplement interval) (1-value) := by
  have hone : polarCxxContains ⟨1000000,1000000⟩ 1 := by
    norm_num [polarCxxContains]
  have hneg := polarCxxIntervalNeg_sound interval value hvalue
  have hadd := polarCxxIntervalAdd_sound ⟨1000000,1000000⟩
    (polarCxxIntervalNeg interval) 1 (-value) hone hneg
  constructor
  · dsimp [polarCxxContains,polarCxxUnitComplement,polarCxxIntervalAdd,
      polarCxxIntervalNeg]
    rw [Int.cast_sub]
    rw [sub_div]
    norm_num
    have hnegLow : -(interval.hi : ℝ)/1000000 ≤ -value := by
      simpa [polarCxxIntervalNeg] using hneg.1
    linarith
  · dsimp [polarCxxContains,polarCxxUnitComplement,polarCxxIntervalAdd,
      polarCxxIntervalNeg]
    rw [Int.cast_sub]
    rw [sub_div]
    norm_num
    have hnegHigh : -value ≤ -(interval.lo : ℝ)/1000000 := by
      simpa [polarCxxIntervalNeg] using hneg.2
    linarith

/-- A successful C++ coordinate tightening retains every exact coordinate
that satisfies the original interval constraint. This checks the image test,
negative-coefficient normalization, outward subtraction/division, and the
final max/min intersection. -/
theorem polar_cxx_tighten_coordinate_retains_point
    (coordinateInterval coefficientInterval restInterval requiredInterval resultInterval :
      PolarCxxInterval)
    (coordinate coefficient rest required : ℝ)
    (hcoordinateValid : coordinateInterval.lo ≤ coordinateInterval.hi)
    (hcoordinate : polarCxxContains coordinateInterval coordinate)
    (hcoefficient : polarCxxContains coefficientInterval coefficient)
    (hrest : polarCxxContains restInterval rest)
    (hrequired : polarCxxContains requiredInterval required)
    (hconstraint : coefficient*coordinate+rest=required)
    (hupdate : polarCxxTightenCoordinate coordinateInterval coefficientInterval
      restInterval requiredInterval = some resultInterval) :
    polarCxxContains resultInterval coordinate := by
  let image := polarCxxIntervalAdd
    (polarCxxIntervalMul coefficientInterval coordinateInterval) restInterval
  let normalized := polarCxxNormalizeConstraint coefficientInterval restInterval requiredInterval
  have hmul := polarCxxIntervalMul_sound coefficientInterval coordinateInterval
    coefficient coordinate hcoefficient hcoordinate
  have himage : polarCxxContains image required := by
    have h := polarCxxIntervalAdd_sound
      (polarCxxIntervalMul coefficientInterval coordinateInterval) restInterval
      (coefficient*coordinate) rest hmul hrest
    simpa [image,hconstraint] using h
  by_cases hdisjoint : image.hi < requiredInterval.lo ∨ image.lo > requiredInterval.hi
  · have hscale : (0:ℝ) < 1000000 := by norm_num
    rcases hdisjoint with hleft | hright
    · have hstrict : (image.hi : ℝ)/1000000 <
          (requiredInterval.lo : ℝ)/1000000 :=
        div_lt_div_of_pos_right (by exact_mod_cast hleft) hscale
      linarith [himage.2, hrequired.1]
    · have hstrict : (image.lo : ℝ)/1000000 >
          (requiredInterval.hi : ℝ)/1000000 :=
        div_lt_div_of_pos_right (by exact_mod_cast hright) hscale
      linarith [himage.1, hrequired.2]
  · let normalizedCoefficient := polarCxxNormalizeReal coefficientInterval coefficient
    let normalizedRest := polarCxxNormalizeReal coefficientInterval rest
    let normalizedRequired := polarCxxNormalizeReal coefficientInterval required
    have hnormalized := polarCxxNormalizeConstraint_sound
      coefficientInterval restInterval requiredInterval coefficient rest required
      hcoefficient hrest hrequired
    have hnormalizedConstraint :
        normalizedCoefficient*coordinate+normalizedRest=normalizedRequired := by
      by_cases hnegative : coefficientInterval.hi < 0
      · simp [normalizedCoefficient,normalizedRest,normalizedRequired,
          polarCxxNormalizeReal,hnegative]
        nlinarith [hconstraint]
      · simp [normalizedCoefficient,normalizedRest,normalizedRequired,
          polarCxxNormalizeReal,hnegative]
        exact hconstraint
    by_cases hpositive : normalized.1.lo > 0
    · have hcoefficientPositive : 0 < normalizedCoefficient := by
        have hscaled : 0 < (normalized.1.lo : ℝ)/1000000 :=
          div_pos (by exact_mod_cast hpositive) (by norm_num)
        linarith [hnormalized.1.1]
      let difference := polarCxxIntervalSub normalized.2.2 normalized.2.1
      let allowed := polarCxxIntervalDiv difference normalized.1
      have hdifference := polarCxxIntervalSub_sound normalized.2.2 normalized.2.1
        normalizedRequired normalizedRest hnormalized.2.2 hnormalized.2.1
      have hallowed := polarCxxIntervalDiv_sound difference normalized.1
        (normalizedRequired-normalizedRest) normalizedCoefficient
        hdifference hnormalized.1 hpositive
      have hquotient :
          (normalizedRequired-normalizedRest)/normalizedCoefficient=coordinate := by
        field_simp [ne_of_gt hcoefficientPositive]
        nlinarith [hnormalizedConstraint]
      have hallowedPoint : polarCxxContains allowed coordinate := by
        simpa [allowed,hquotient] using hallowed
      have hintersection := polarCxxIntersect_contains coordinateInterval allowed coordinate
        hcoordinate hallowedPoint
      have hclip : polarCxxClip coordinateInterval allowed = some resultInterval := by
        simpa [polarCxxTightenCoordinate,image,normalized,hdisjoint,hpositive,allowed]
          using hupdate
      unfold polarCxxClip at hclip
      by_cases hvalid : (polarCxxIntersect coordinateInterval allowed).lo ≤
          (polarCxxIntersect coordinateInterval allowed).hi
      · simp [hvalid] at hclip
        cases hclip
        exact hintersection
      · simp [hvalid] at hclip
    · have hsame : resultInterval = coordinateInterval := by
        simp [polarCxxTightenCoordinate,image,normalized,hdisjoint,hpositive,
          hcoordinateValid] at hupdate
        exact hupdate.symm
      simpa [hsame] using hcoordinate

/-- One exact witness row remains enclosed after all six successful C++
coordinate updates. The hypotheses state the two wall points' exact row
coordinates; interval-operation soundness supplies every candidate enclosure. -/
theorem polar_cxx_placed_witness_sweep_retains_points
    (state : PolarCxxWitnessState) (row : PolarCxxWitnessRow)
    (exactRow : PolarCxxExactWitnessRow)
    (xAtInterval zAtInterval : PolarCxxInterval) (xAtThree zAtThree : ℝ)
    (output : PolarCxxWitnessState)
    (lowerHeight lowerZ upperHeight upperX : ℝ)
    (hrowX : polarCxxContains row.x exactRow.x)
    (hrowY : polarCxxContains row.y exactRow.y)
    (hrowZ : polarCxxContains row.z exactRow.z)
    (hxAt : polarCxxContains xAtInterval xAtThree)
    (hzAt : polarCxxContains zAtInterval zAtThree)
    (hstateLowerHeight : polarCxxContains state.lowerHeight lowerHeight)
    (hstateLowerZ : polarCxxContains state.lowerZ lowerZ)
    (hstateUpperHeight : polarCxxContains state.upperHeight upperHeight)
    (hstateUpperX : polarCxxContains state.upperX upperX)
    (hlowerWall : -1/2 ≤ exactRow.lowerComponent ∧ exactRow.lowerComponent ≤ 1/2)
    (hupperWall : -1/2 ≤ exactRow.upperComponent ∧ exactRow.upperComponent ≤ 1/2)
    (hoffsetEq : -(exactRow.x*xAtThree+exactRow.z*zAtThree) =
      -(exactRow.x*xAtThree)-exactRow.z*zAtThree)
    (hlowerEq : exactRow.y*lowerHeight+
      (-(exactRow.x*xAtThree)-exactRow.z*zAtThree)+exactRow.z*lowerZ =
        exactRow.lowerComponent)
    (hupperEq : exactRow.y*upperHeight+
      (-(exactRow.x*xAtThree)-exactRow.z*zAtThree)+exactRow.z+exactRow.x*upperX =
        exactRow.upperComponent)
    (hsweep : polarCxxPlacedWitnessSweep state row xAtInterval zAtInterval output) :
    polarCxxContains output.lowerHeight lowerHeight ∧
    polarCxxContains output.lowerZ lowerZ ∧
    polarCxxContains output.upperHeight upperHeight ∧
    polarCxxContains output.upperX upperX := by
  rcases hsweep with
    ⟨lowerHeight',lowerZ',upperHeight',upperX',upperX'',dz',
      hLower,hZ,hUpper,hX,hX2,hDz,hOutput⟩
  let offsetInterval := polarCxxWitnessOffset row xAtInterval zAtInterval
  let offsetValue := -(exactRow.x*xAtThree+exactRow.z*zAtThree)
  have hrowXAt := polarCxxIntervalMul_sound row.x xAtInterval
    exactRow.x xAtThree hrowX hxAt
  have hrowZAt := polarCxxIntervalMul_sound row.z zAtInterval
    exactRow.z zAtThree hrowZ hzAt
  have hnegXAt := polarCxxIntervalNeg_sound
    (polarCxxIntervalMul row.x xAtInterval) (exactRow.x*xAtThree) hrowXAt
  have hnegXAtProduct : polarCxxContains
      (polarCxxIntervalNeg (polarCxxIntervalMul row.x xAtInterval))
      (-exactRow.x*xAtThree) := by
    simpa [neg_mul] using hnegXAt
  have hoffsetSub := polarCxxIntervalSub_sound
    (polarCxxIntervalNeg (polarCxxIntervalMul row.x xAtInterval))
    (polarCxxIntervalMul row.z zAtInterval)
    (-exactRow.x*xAtThree) (exactRow.z*zAtThree) hnegXAtProduct hrowZAt
  have hoffset : polarCxxContains offsetInterval offsetValue := by
    dsimp [offsetInterval,polarCxxWitnessOffset,offsetValue]
    rw [hoffsetEq]
    simpa [neg_mul] using hoffsetSub

  have hhalfLower : polarCxxContains polarCxxWitnessHalfUnit exactRow.lowerComponent := by
    norm_num [polarCxxContains,polarCxxWitnessHalfUnit]
    constructor <;> nlinarith [hlowerWall.1,hlowerWall.2]
  have hhalfUpper : polarCxxContains polarCxxWitnessHalfUnit exactRow.upperComponent := by
    norm_num [polarCxxContains,polarCxxWitnessHalfUnit]
    constructor <;> nlinarith [hupperWall.1,hupperWall.2]
  have hgapBounds : -1 ≤ exactRow.upperComponent-exactRow.lowerComponent ∧
      exactRow.upperComponent-exactRow.lowerComponent ≤ 1 := by
    constructor <;> nlinarith [hlowerWall.1,hlowerWall.2,hupperWall.1,hupperWall.2]
  have hfullGap : polarCxxContains polarCxxWitnessFullUnit
      (exactRow.upperComponent-exactRow.lowerComponent) := by
    norm_num [polarCxxContains,polarCxxWitnessFullUnit]
    constructor <;> nlinarith [hgapBounds.1,hgapBounds.2]

  have hrestLowerHeight := polarCxxIntervalMul_sound row.z state.lowerZ
    exactRow.z lowerZ hrowZ hstateLowerZ
  have hrestLowerHeight' := polarCxxIntervalAdd_sound offsetInterval
    (polarCxxIntervalMul row.z state.lowerZ) offsetValue
    (exactRow.z*lowerZ) hoffset hrestLowerHeight
  have hlowerConstraint : exactRow.y*lowerHeight+
      (offsetValue+exactRow.z*lowerZ)=exactRow.lowerComponent := by
    rw [← hoffsetEq] at hlowerEq
    nlinarith [hlowerEq]
  have hLowerRetained := polar_cxx_tighten_coordinate_retains_point
    state.lowerHeight row.y (polarCxxIntervalAdd offsetInterval
      (polarCxxIntervalMul row.z state.lowerZ)) polarCxxWitnessHalfUnit lowerHeight'
    lowerHeight exactRow.y (offsetValue+exactRow.z*lowerZ)
    exactRow.lowerComponent
    (polarCxxContains_interval_valid state.lowerHeight lowerHeight hstateLowerHeight)
    hstateLowerHeight hrowY hrestLowerHeight' hhalfLower hlowerConstraint hLower

  have hrestLowerZ := polarCxxIntervalMul_sound row.y lowerHeight'
    exactRow.y lowerHeight hrowY hLowerRetained
  have hrestLowerZ' := polarCxxIntervalAdd_sound offsetInterval
    (polarCxxIntervalMul row.y lowerHeight') offsetValue
    (exactRow.y*lowerHeight) hoffset hrestLowerZ
  have hlowerZConstraint : exactRow.z*lowerZ+
      (offsetValue+exactRow.y*lowerHeight)=exactRow.lowerComponent := by
    rw [← hoffsetEq] at hlowerEq
    nlinarith [hlowerEq]
  have hLowerZRetained := polar_cxx_tighten_coordinate_retains_point
    state.lowerZ row.z (polarCxxIntervalAdd offsetInterval
      (polarCxxIntervalMul row.y lowerHeight')) polarCxxWitnessHalfUnit lowerZ'
    lowerZ exactRow.z (offsetValue+exactRow.y*lowerHeight)
    exactRow.lowerComponent
    (polarCxxContains_interval_valid state.lowerZ lowerZ hstateLowerZ)
    hstateLowerZ hrowZ hrestLowerZ' hhalfLower hlowerZConstraint hZ

  have hrowZOne : polarCxxContains row.z exactRow.z := hrowZ
  have hoffsetZ := polarCxxIntervalAdd_sound offsetInterval row.z
    offsetValue exactRow.z hoffset hrowZOne
  have hrowXUpper := polarCxxIntervalMul_sound row.x state.upperX
    exactRow.x upperX hrowX hstateUpperX
  have hrestUpperHeight := polarCxxIntervalAdd_sound
    (polarCxxIntervalAdd offsetInterval row.z) (polarCxxIntervalMul row.x state.upperX)
    (offsetValue+exactRow.z) (exactRow.x*upperX) hoffsetZ hrowXUpper
  have hupperHeightConstraint : exactRow.y*upperHeight+
      (offsetValue+exactRow.z+exactRow.x*upperX)=exactRow.upperComponent := by
    rw [← hoffsetEq] at hupperEq
    nlinarith [hupperEq]
  have hUpperHeightRetained := polar_cxx_tighten_coordinate_retains_point
    state.upperHeight row.y
    (polarCxxIntervalAdd (polarCxxIntervalAdd offsetInterval row.z)
      (polarCxxIntervalMul row.x state.upperX)) polarCxxWitnessHalfUnit upperHeight'
    upperHeight exactRow.y (offsetValue+exactRow.z+exactRow.x*upperX)
    exactRow.upperComponent
    (polarCxxContains_interval_valid state.upperHeight upperHeight hstateUpperHeight)
    hstateUpperHeight hrowY hrestUpperHeight hhalfUpper hupperHeightConstraint hUpper

  have hrowYUpper := polarCxxIntervalMul_sound row.y upperHeight'
    exactRow.y upperHeight hrowY hUpperHeightRetained
  have hrestUpperX := polarCxxIntervalAdd_sound (polarCxxIntervalAdd offsetInterval row.z)
    (polarCxxIntervalMul row.y upperHeight') (offsetValue+exactRow.z)
    (exactRow.y*upperHeight) hoffsetZ hrowYUpper
  have hupperXConstraint : exactRow.x*upperX+
      (offsetValue+exactRow.z+exactRow.y*upperHeight)=exactRow.upperComponent := by
    rw [← hoffsetEq] at hupperEq
    nlinarith [hupperEq]
  have hUpperXRetained := polar_cxx_tighten_coordinate_retains_point
    state.upperX row.x
    (polarCxxIntervalAdd (polarCxxIntervalAdd offsetInterval row.z)
      (polarCxxIntervalMul row.y upperHeight')) polarCxxWitnessHalfUnit upperX'
    upperX exactRow.x (offsetValue+exactRow.z+exactRow.y*upperHeight)
    exactRow.upperComponent
    (polarCxxContains_interval_valid state.upperX upperX hstateUpperX)
    hstateUpperX hrowX hrestUpperX hhalfUpper hupperXConstraint hX

  have hheightDifference := polarCxxIntervalSub_sound upperHeight' lowerHeight'
    upperHeight lowerHeight hUpperHeightRetained hLowerRetained
  have hdepthDifference := polarCxxUnitComplement_contains lowerZ' lowerZ hLowerZRetained
  have hrowYDelta := polarCxxIntervalMul_sound row.y (polarCxxIntervalSub upperHeight' lowerHeight')
    exactRow.y (upperHeight-lowerHeight) hrowY hheightDifference
  have hrowZDelta := polarCxxIntervalMul_sound row.z (polarCxxUnitComplement lowerZ')
    exactRow.z (1-lowerZ) hrowZ hdepthDifference
  have hrestJointUpperX := polarCxxIntervalAdd_sound
    (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight' lowerHeight'))
    (polarCxxIntervalMul row.z (polarCxxUnitComplement lowerZ'))
    (exactRow.y*(upperHeight-lowerHeight)) (exactRow.z*(1-lowerZ))
    hrowYDelta hrowZDelta
  have hjointConstraint : exactRow.x*upperX+
      (exactRow.y*(upperHeight-lowerHeight)+exactRow.z*(1-lowerZ)) =
      exactRow.upperComponent-exactRow.lowerComponent := by
    have hsubtract :
        (exactRow.y*upperHeight+(offsetValue+exactRow.z+exactRow.x*upperX)) -
          (exactRow.y*lowerHeight+(offsetValue+exactRow.z*lowerZ)) =
          exactRow.upperComponent-exactRow.lowerComponent := by
      rw [hupperHeightConstraint,hlowerConstraint]
    have hgroup :
        (exactRow.y*upperHeight+offsetValue+exactRow.z+exactRow.x*upperX) -
          (exactRow.y*lowerHeight+offsetValue+exactRow.z*lowerZ) =
        (exactRow.y*upperHeight+(offsetValue+exactRow.z+exactRow.x*upperX)) -
          (exactRow.y*lowerHeight+(offsetValue+exactRow.z*lowerZ)) := by ring
    calc
      _ = (exactRow.y*upperHeight+offsetValue+exactRow.z+exactRow.x*upperX) -
          (exactRow.y*lowerHeight+offsetValue+exactRow.z*lowerZ) := by ring
      _ = _ := hgroup.trans hsubtract
  have hUpperXSecondRetained := polar_cxx_tighten_coordinate_retains_point
    upperX' row.x
    (polarCxxIntervalAdd
      (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight' lowerHeight'))
      (polarCxxIntervalMul row.z (polarCxxUnitComplement lowerZ')))
    polarCxxWitnessFullUnit upperX'' upperX exactRow.x
    (exactRow.y*(upperHeight-lowerHeight)+exactRow.z*(1-lowerZ))
    (exactRow.upperComponent-exactRow.lowerComponent)
    (polarCxxContains_interval_valid upperX' upperX hUpperXRetained)
    hUpperXRetained hrowX hrestJointUpperX hfullGap hjointConstraint hX2

  have hrowXSecond := polarCxxIntervalMul_sound row.x upperX''
    exactRow.x upperX hrowX hUpperXSecondRetained
  have hrestJointDz := polarCxxIntervalAdd_sound
    (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight' lowerHeight'))
    (polarCxxIntervalMul row.x upperX'')
    (exactRow.y*(upperHeight-lowerHeight)) (exactRow.x*upperX)
    hrowYDelta hrowXSecond
  have hjointDzConstraint : exactRow.z*(1-lowerZ)+
      (exactRow.y*(upperHeight-lowerHeight)+exactRow.x*upperX) =
      exactRow.upperComponent-exactRow.lowerComponent := by
    have hsubtract :
        (exactRow.y*upperHeight+(offsetValue+exactRow.z+exactRow.x*upperX)) -
          (exactRow.y*lowerHeight+(offsetValue+exactRow.z*lowerZ)) =
          exactRow.upperComponent-exactRow.lowerComponent := by
      rw [hupperHeightConstraint,hlowerConstraint]
    have hgroup :
        (exactRow.y*upperHeight+offsetValue+exactRow.z+exactRow.x*upperX) -
          (exactRow.y*lowerHeight+offsetValue+exactRow.z*lowerZ) =
        (exactRow.y*upperHeight+(offsetValue+exactRow.z+exactRow.x*upperX)) -
          (exactRow.y*lowerHeight+(offsetValue+exactRow.z*lowerZ)) := by ring
    calc
      _ = (exactRow.y*upperHeight+offsetValue+exactRow.z+exactRow.x*upperX) -
          (exactRow.y*lowerHeight+offsetValue+exactRow.z*lowerZ) := by ring
      _ = _ := hgroup.trans hsubtract
  have hDzRetained := polar_cxx_tighten_coordinate_retains_point
    (polarCxxUnitComplement lowerZ') row.z
    (polarCxxIntervalAdd
      (polarCxxIntervalMul row.y (polarCxxIntervalSub upperHeight' lowerHeight'))
      (polarCxxIntervalMul row.x upperX'')) polarCxxWitnessFullUnit dz'
    (1-lowerZ) exactRow.z
    (exactRow.y*(upperHeight-lowerHeight)+exactRow.x*upperX)
    (exactRow.upperComponent-exactRow.lowerComponent)
    (polarCxxContains_interval_valid (polarCxxUnitComplement lowerZ') (1-lowerZ)
      hdepthDifference)
    hdepthDifference hrowZ hrestJointDz hfullGap hjointDzConstraint hDz
  have hLowerZFinal := polarCxxUnitComplement_contains dz' (1-lowerZ) hDzRetained
  have hLowerZFinal' : polarCxxContains (polarCxxUnitComplement dz') lowerZ := by
    have hdouble : 1-(1-lowerZ)=lowerZ := by ring
    rw [← hdouble]
    exact hLowerZFinal
  cases hOutput
  exact ⟨hLowerRetained,hLowerZFinal',hUpperHeightRetained,hUpperXSecondRetained⟩

/-- The two true wall witnesses remain inside the returned intervals across
the complete two-row, two-sweep C++ update sequence. -/
theorem polar_cxx_placed_witness_pass_retains_points
    (row0 row1 : PolarCxxWitnessRow)
    (exactRow0 exactRow1 : PolarCxxExactWitnessRow)
    (xAtInterval zAtInterval : PolarCxxInterval) (xAtThree zAtThree : ℝ)
    (output : PolarCxxWitnessState)
    (lowerHeight lowerZ upperHeight upperX : ℝ)
    (hrow0X : polarCxxContains row0.x exactRow0.x)
    (hrow0Y : polarCxxContains row0.y exactRow0.y)
    (hrow0Z : polarCxxContains row0.z exactRow0.z)
    (hrow1X : polarCxxContains row1.x exactRow1.x)
    (hrow1Y : polarCxxContains row1.y exactRow1.y)
    (hrow1Z : polarCxxContains row1.z exactRow1.z)
    (hxAt : polarCxxContains xAtInterval xAtThree)
    (hzAt : polarCxxContains zAtInterval zAtThree)
    (hlowerStart : -3 ≤ lowerHeight ∧ lowerHeight ≤ -2)
    (hlowerZStart : 0 ≤ lowerZ ∧ lowerZ ≤ 1)
    (hupperStart : 2 ≤ upperHeight ∧ upperHeight ≤ 3)
    (hupperXStart : 0 ≤ upperX ∧ upperX ≤ 1)
    (hcontact0 : PolarCxxExactWitnessContact exactRow0
      xAtThree zAtThree lowerHeight lowerZ upperHeight upperX)
    (hcontact1 : PolarCxxExactWitnessContact exactRow1
      xAtThree zAtThree lowerHeight lowerZ upperHeight upperX)
    (hpass : polarCxxPlacedWitnessPass row0 row1 xAtInterval zAtInterval output) :
    polarCxxContains output.lowerHeight lowerHeight ∧
    polarCxxContains output.lowerZ lowerZ ∧
    polarCxxContains output.upperHeight upperHeight ∧
    polarCxxContains output.upperX upperX := by
  rcases hpass with ⟨state1,state2,state3,hSweep1,hSweep2,hSweep3,hSweep4⟩
  have hinitLowerHeight : polarCxxContains polarCxxWitnessInitial.lowerHeight lowerHeight := by
    norm_num [polarCxxWitnessInitial,polarCxxContains]
    exact hlowerStart
  have hinitLowerZ : polarCxxContains polarCxxWitnessInitial.lowerZ lowerZ := by
    simpa [polarCxxWitnessInitial,polarCxxWitnessUnit,polarCxxContains] using hlowerZStart
  have hinitUpperHeight : polarCxxContains polarCxxWitnessInitial.upperHeight upperHeight := by
    norm_num [polarCxxWitnessInitial,polarCxxContains]
    exact hupperStart
  have hinitUpperX : polarCxxContains polarCxxWitnessInitial.upperX upperX := by
    simpa [polarCxxWitnessInitial,polarCxxWitnessUnit,polarCxxContains] using hupperXStart
  have hoffsetEq0 : -(exactRow0.x*xAtThree+exactRow0.z*zAtThree) =
      -(exactRow0.x*xAtThree)-exactRow0.z*zAtThree := by ring
  have hoffsetEq1 : -(exactRow1.x*xAtThree+exactRow1.z*zAtThree) =
      -(exactRow1.x*xAtThree)-exactRow1.z*zAtThree := by ring
  have hlowerEq0 : exactRow0.y*lowerHeight+
      (-(exactRow0.x*xAtThree)-exactRow0.z*zAtThree)+exactRow0.z*lowerZ =
      exactRow0.lowerComponent := by
    rw [← hoffsetEq0]
    exact hcontact0.lowerEquation
  have hlowerEq1 : exactRow1.y*lowerHeight+
      (-(exactRow1.x*xAtThree)-exactRow1.z*zAtThree)+exactRow1.z*lowerZ =
      exactRow1.lowerComponent := by
    rw [← hoffsetEq1]
    exact hcontact1.lowerEquation
  have hupperEq0 : exactRow0.y*upperHeight+
      (-(exactRow0.x*xAtThree)-exactRow0.z*zAtThree)+exactRow0.z+exactRow0.x*upperX =
      exactRow0.upperComponent := by
    rw [← hoffsetEq0]
    exact hcontact0.upperEquation
  have hupperEq1 : exactRow1.y*upperHeight+
      (-(exactRow1.x*xAtThree)-exactRow1.z*zAtThree)+exactRow1.z+exactRow1.x*upperX =
      exactRow1.upperComponent := by
    rw [← hoffsetEq1]
    exact hcontact1.upperEquation
  have hstate1 := polar_cxx_placed_witness_sweep_retains_points
    polarCxxWitnessInitial row0 exactRow0 xAtInterval zAtInterval xAtThree zAtThree state1
    lowerHeight lowerZ upperHeight upperX hrow0X hrow0Y hrow0Z hxAt hzAt
    hinitLowerHeight hinitLowerZ hinitUpperHeight hinitUpperX
    ⟨hcontact0.lowerComponentLo,hcontact0.lowerComponentHi⟩
    ⟨hcontact0.upperComponentLo,hcontact0.upperComponentHi⟩
    hoffsetEq0 hlowerEq0 hupperEq0 hSweep1
  have hstate2 := polar_cxx_placed_witness_sweep_retains_points
    state1 row1 exactRow1 xAtInterval zAtInterval xAtThree zAtThree state2
    lowerHeight lowerZ upperHeight upperX hrow1X hrow1Y hrow1Z hxAt hzAt
    hstate1.1 hstate1.2.1 hstate1.2.2.1 hstate1.2.2.2
    ⟨hcontact1.lowerComponentLo,hcontact1.lowerComponentHi⟩
    ⟨hcontact1.upperComponentLo,hcontact1.upperComponentHi⟩
    hoffsetEq1 hlowerEq1 hupperEq1 hSweep2
  have hstate3 := polar_cxx_placed_witness_sweep_retains_points
    state2 row0 exactRow0 xAtInterval zAtInterval xAtThree zAtThree state3
    lowerHeight lowerZ upperHeight upperX hrow0X hrow0Y hrow0Z hxAt hzAt
    hstate2.1 hstate2.2.1 hstate2.2.2.1 hstate2.2.2.2
    ⟨hcontact0.lowerComponentLo,hcontact0.lowerComponentHi⟩
    ⟨hcontact0.upperComponentLo,hcontact0.upperComponentHi⟩
    hoffsetEq0 hlowerEq0 hupperEq0 hSweep3
  exact polar_cxx_placed_witness_sweep_retains_points
    state3 row1 exactRow1 xAtInterval zAtInterval xAtThree zAtThree output
    lowerHeight lowerZ upperHeight upperX hrow1X hrow1Y hrow1Z hxAt hzAt
    hstate3.1 hstate3.2.1 hstate3.2.2.1 hstate3.2.2.2
    ⟨hcontact1.lowerComponentLo,hcontact1.lowerComponentHi⟩
    ⟨hcontact1.upperComponentLo,hcontact1.upperComponentHi⟩
    hoffsetEq1 hlowerEq1 hupperEq1 hSweep4

theorem polar_placed_wall_witness_pass_certificate
    (row0 row1 : PolarCxxWitnessRow)
    (exactRow0 exactRow1 : PolarCxxExactWitnessRow)
    (xAtInterval zAtInterval : PolarCxxInterval) (xAtThree zAtThree : ℝ)
    (output : PolarCxxWitnessState)
    (lowerHeight lowerZ upperHeight upperX : ℝ)
    (hrow0X : polarCxxContains row0.x exactRow0.x)
    (hrow0Y : polarCxxContains row0.y exactRow0.y)
    (hrow0Z : polarCxxContains row0.z exactRow0.z)
    (hrow1X : polarCxxContains row1.x exactRow1.x)
    (hrow1Y : polarCxxContains row1.y exactRow1.y)
    (hrow1Z : polarCxxContains row1.z exactRow1.z)
    (hxAt : polarCxxContains xAtInterval xAtThree)
    (hzAt : polarCxxContains zAtInterval zAtThree)
    (hlowerStart : -3 ≤ lowerHeight ∧ lowerHeight ≤ -2)
    (hlowerZStart : 0 ≤ lowerZ ∧ lowerZ ≤ 1)
    (hupperStart : 2 ≤ upperHeight ∧ upperHeight ≤ 3)
    (hupperXStart : 0 ≤ upperX ∧ upperX ≤ 1)
    (hcontact0 : PolarCxxExactWitnessContact exactRow0
      xAtThree zAtThree lowerHeight lowerZ upperHeight upperX)
    (hcontact1 : PolarCxxExactWitnessContact exactRow1
      xAtThree zAtThree lowerHeight lowerZ upperHeight upperX)
    (hpass : polarCxxPlacedWitnessPass row0 row1 xAtInterval zAtInterval output) :
    polarCxxPlacedWallSqrtFloorsExact output ∧
    polarCxxContains output.lowerHeight lowerHeight ∧
    polarCxxContains output.lowerZ lowerZ ∧
    polarCxxContains output.upperHeight upperHeight ∧
    polarCxxContains output.upperX upperX := by
  have hroots := polar_placed_wall_sqrt_calls_exact_of_cxx_pass
    row0 row1 xAtInterval zAtInterval output hpass
  have hpoints := polar_cxx_placed_witness_pass_retains_points
    row0 row1 exactRow0 exactRow1 xAtInterval zAtInterval xAtThree zAtThree output
    lowerHeight lowerZ upperHeight upperX hrow0X hrow0Y hrow0Z hrow1X hrow1Y hrow1Z
    hxAt hzAt hlowerStart hlowerZStart hupperStart hupperXStart hcontact0 hcontact1 hpass
  exact ⟨hroots,hpoints.1,hpoints.2.1,hpoints.2.2.1,hpoints.2.2.2⟩

theorem polar_cxx_unit_update_retains_point
    (current : PolarCxxInterval) (update : PolarCxxUnitUpdate)
    (result : PolarCxxInterval) (value : ℝ)
    (hcurrent : polarCxxContains current value)
    (hcurrentValid : 0 ≤ current.lo ∧ current.lo ≤ current.hi ∧
      current.hi ≤ 1000000)
    (hupdate : polarCxxApplyUnitUpdate current update = some result)
    (hpoint : polarCxxUnitUpdatePointwise value update) :
    polarCxxContains result value := by
  cases update with
  | keep =>
      simp [polarCxxApplyUnitUpdate] at hupdate
      cases hupdate
      exact hcurrent
  | tighten coefficient rest required =>
      rcases hpoint with ⟨c,r,q,hc,hr,hq,hconstraint⟩
      exact polar_cxx_tighten_coordinate_retains_point
        current coefficient rest required result value c r q
        hcurrentValid.2.1 hcurrent hc hr hq hconstraint hupdate
  | complementTighten coefficient rest required =>
      rcases hpoint with ⟨c,r,q,hc,hr,hq,hconstraint⟩
      have hreflectValid := polar_cxx_unit_complement_preserves current
        hcurrentValid.1 hcurrentValid.2.1 hcurrentValid.2.2
      have hreflectContains := polarCxxUnitComplement_contains current value hcurrent
      simp only [polarCxxApplyUnitUpdate] at hupdate
      cases hstep : polarCxxTightenCoordinate (polarCxxUnitComplement current)
          coefficient rest required with
      | none => simp [hstep] at hupdate
      | some narrowed =>
          simp [hstep] at hupdate
          have hnarrowed := polar_cxx_tighten_coordinate_retains_point
            (polarCxxUnitComplement current) coefficient rest required narrowed
            (1-value) c r q hreflectValid.2.1 hreflectContains hc hr hq
            hconstraint hstep
          have hresult0 := polarCxxUnitComplement_contains narrowed (1-value) hnarrowed
          have hdouble : 1-(1-value)=value := by ring
          have hresult : polarCxxContains (polarCxxUnitComplement narrowed) value := by
            rw [← hdouble]
            exact hresult0
          cases hupdate
          exact hresult

theorem polar_cxx_unit_updates_retain_point
    (current : PolarCxxInterval) (updates : List PolarCxxUnitUpdate)
    (result : PolarCxxInterval) (value : ℝ)
    (hcurrent : polarCxxContains current value)
    (hcurrentValid : 0 ≤ current.lo ∧ current.lo ≤ current.hi ∧
      current.hi ≤ 1000000)
    (hupdates : polarCxxApplyUnitUpdates current updates = some result)
    (hpointwise : ∀ update ∈ updates, polarCxxUnitUpdatePointwise value update) :
    polarCxxContains result value := by
  induction updates generalizing current result with
  | nil =>
      simp [polarCxxApplyUnitUpdates] at hupdates
      cases hupdates
      exact hcurrent
  | cons update rest ih =>
      simp only [polarCxxApplyUnitUpdates] at hupdates
      cases hstep : polarCxxApplyUnitUpdate current update with
      | none => simp [hstep] at hupdates
      | some next =>
          simp [hstep] at hupdates
          have hnextValid := polar_cxx_unit_update_preserves
            current update next hcurrentValid hstep
          have hnextContains := polar_cxx_unit_update_retains_point
            current update next value hcurrent hcurrentValid hstep
            (hpointwise update (by simp))
          have hrest : ∀ item ∈ rest, polarCxxUnitUpdatePointwise value item := by
            intro item hmem
            exact hpointwise item (List.mem_cons_of_mem update hmem)
          exact ih next result hnextContains hnextValid hupdates hrest

theorem polar_cxx_intersection_chain_retains_point
    (current : PolarCxxInterval) (candidates : List PolarCxxInterval)
    (result : PolarCxxInterval) (value : ℝ)
    (hcurrent : polarCxxContains current value)
    (hchain : polarCxxIntersectAll current candidates = some result)
    (hcandidates : ∀ candidate ∈ candidates, polarCxxContains candidate value) :
    polarCxxContains result value := by
  induction candidates generalizing current result with
  | nil =>
      simp [polarCxxIntersectAll] at hchain
      cases hchain
      exact hcurrent
  | cons candidate rest ih =>
      simp only [polarCxxIntersectAll] at hchain
      by_cases hvalid : (polarCxxIntersect current candidate).lo ≤
          (polarCxxIntersect current candidate).hi
      · simp [hvalid] at hchain
        have hnext := polarCxxIntersect_contains current candidate value
          hcurrent (hcandidates candidate (by simp))
        have hrest : ∀ item ∈ rest, polarCxxContains item value := by
          intro item hmem
          exact hcandidates item (List.mem_cons_of_mem candidate hmem)
        exact ih (polarCxxIntersect current candidate) result hnext hchain hrest
      · simp [hvalid] at hchain

/-- Endpoint ranges returned by the C++ witness update chains still contain
the exact upper-x, lower-z, lower-height and upper-height wall witnesses,
provided each outward candidate interval encloses its exact constraint. -/
theorem polar_placed_wall_updates_retain_true_coordinates
    (xCandidates lowerHeightCandidates upperHeightCandidates : List PolarCxxInterval)
    (zUpdates : List PolarCxxUnitUpdate)
    (xResult zResult lowerHeightResult upperHeightResult : PolarCxxInterval)
    (x z lowerHeight upperHeight : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (hlower : -3 ≤ lowerHeight ∧ lowerHeight ≤ -2)
    (hupper : 2 ≤ upperHeight ∧ upperHeight ≤ 3)
    (hxCandidates : ∀ candidate ∈ xCandidates, polarCxxContains candidate x)
    (hlowerCandidates : ∀ candidate ∈ lowerHeightCandidates,
      polarCxxContains candidate lowerHeight)
    (hupperCandidates : ∀ candidate ∈ upperHeightCandidates,
      polarCxxContains candidate upperHeight)
    (hzPointwise : ∀ update ∈ zUpdates, polarCxxUnitUpdatePointwise z update)
    (hxChain : polarCxxIntersectAll ⟨0,1000000⟩ xCandidates = some xResult)
    (hzChain : polarCxxApplyUnitUpdates ⟨0,1000000⟩ zUpdates = some zResult)
    (hlowerChain : polarCxxIntersectAll ⟨-3000000,-2000000⟩
      lowerHeightCandidates = some lowerHeightResult)
    (hupperChain : polarCxxIntersectAll ⟨2000000,3000000⟩
      upperHeightCandidates = some upperHeightResult) :
    polarCxxContains xResult x ∧ polarCxxContains zResult z ∧
    polarCxxContains lowerHeightResult lowerHeight ∧
    polarCxxContains upperHeightResult upperHeight := by
  have hxInitial : polarCxxContains ⟨0,1000000⟩ x := by
    simpa [polarCxxContains] using hx
  have hzInitial : polarCxxContains ⟨0,1000000⟩ z := by
    simpa [polarCxxContains] using hz
  have hlowerInitial : polarCxxContains ⟨-3000000,-2000000⟩ lowerHeight := by
    norm_num [polarCxxContains]
    exact hlower
  have hupperInitial : polarCxxContains ⟨2000000,3000000⟩ upperHeight := by
    norm_num [polarCxxContains]
    exact hupper
  have hxRetained := polar_cxx_intersection_chain_retains_point
    ⟨0,1000000⟩ xCandidates xResult x hxInitial hxChain hxCandidates
  have hzRetained := polar_cxx_unit_updates_retain_point
    ⟨0,1000000⟩ zUpdates zResult z hzInitial ⟨by norm_num,by norm_num,by norm_num⟩
    hzChain hzPointwise
  have hlowerRetained := polar_cxx_intersection_chain_retains_point
    ⟨-3000000,-2000000⟩ lowerHeightCandidates lowerHeightResult lowerHeight
    hlowerInitial hlowerChain hlowerCandidates
  have hupperRetained := polar_cxx_intersection_chain_retains_point
    ⟨2000000,3000000⟩ upperHeightCandidates upperHeightResult upperHeight
    hupperInitial hupperChain hupperCandidates
  exact ⟨hxRetained,hzRetained,hlowerRetained,hupperRetained⟩

def polarBoundsMinAbs (lo hi : ℤ) : ℤ := max 0 (max lo (-hi))

def polarBoundsMaxAbs (lo hi : ℤ) : ℤ := max (abs lo) (abs hi)

def polarBoundsSquareLower (lo hi : ℤ) : ℤ :=
  polarCxxDown (polarBoundsMinAbs lo hi ^ 2) 1000000

def polarBoundsSquareUpper (lo hi : ℤ) : ℤ :=
  polarCxxUp (polarBoundsMaxAbs lo hi ^ 2) 1000000

def polarCxxIntervalSquare (a : PolarCxxInterval) : PolarCxxInterval :=
  ⟨polarBoundsSquareLower a.lo a.hi,polarBoundsSquareUpper a.lo a.hi⟩

def polarCxxLowPolarRows (advance pitch vertical : PolarCxxInterval) :
    PolarCxxWitnessRow × PolarCxxWitnessRow :=
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let inverseRootTwo : PolarCxxInterval := ⟨707106,707107⟩
  let denominator := polarCxxIntervalAdd one vertical
  let xx := polarCxxIntervalSub one
    (polarCxxIntervalDiv (polarCxxIntervalSquare advance) denominator)
  let xz := polarCxxIntervalDiv
    (polarCxxIntervalMul (polarCxxIntervalNeg advance) pitch) denominator
  let zz := polarCxxIntervalSub one
    (polarCxxIntervalDiv (polarCxxIntervalSquare pitch) denominator)
  (⟨polarCxxIntervalMul (polarCxxIntervalSub xx xz) inverseRootTwo,
    polarCxxIntervalMul (polarCxxIntervalSub pitch advance) inverseRootTwo,
    polarCxxIntervalMul (polarCxxIntervalSub xz zz) inverseRootTwo⟩,
   ⟨polarCxxIntervalMul (polarCxxIntervalAdd xx xz) inverseRootTwo,
    polarCxxIntervalNeg (polarCxxIntervalMul
      (polarCxxIntervalAdd advance pitch) inverseRootTwo),
    polarCxxIntervalMul (polarCxxIntervalAdd xz zz) inverseRootTwo⟩)

noncomputable def polarCxxRealLowPolarRows (advance pitch vertical : ℝ) :
    PolarCxxRealRow × PolarCxxRealRow :=
  let q := 1/Real.sqrt 2
  let xx := 1-advance^2/(1+vertical)
  let xz := (-advance)*pitch/(1+vertical)
  let zz := 1-pitch^2/(1+vertical)
  (⟨(xx-xz)*q,(pitch-advance)*q,(xz-zz)*q⟩,
   ⟨(xx+xz)*q,-((advance+pitch)*q),(xz+zz)*q⟩)

structure PolarCxxLowPolarPlacementFrame where
  advance : PolarCxxInterval
  pitch : PolarCxxInterval
  vertical : PolarCxxInterval
  row0 : PolarCxxWitnessRow
  row1 : PolarCxxWitnessRow
  crossing0 : PolarCxxInterval
  crossing1 : PolarCxxInterval
  level0 : PolarCxxInterval
  level1 : PolarCxxInterval

def polarCxxEncloseLowPolarFrame (advance pitch vertical : PolarCxxInterval) :
    PolarCxxLowPolarPlacementFrame :=
  let rows := polarCxxLowPolarRows advance pitch vertical
  let width := polarCxxIntervalDiv vertical advance
  let slope := polarCxxIntervalDiv pitch vertical
  ⟨advance,pitch,vertical,rows.1,rows.2,
    polarCxxIntervalSub rows.1.y (polarCxxIntervalMul width rows.1.x),
    polarCxxIntervalSub rows.2.y (polarCxxIntervalMul width rows.2.x),
    polarCxxIntervalSub rows.1.z (polarCxxIntervalMul slope rows.1.y),
    polarCxxIntervalSub rows.2.z (polarCxxIntervalMul slope rows.2.y)⟩

def polarCxxAxisXAtThree
    (frame : PolarCxxLowPolarPlacementFrame) (crossing : PolarCxxInterval) :
    PolarCxxInterval :=
  polarCxxIntervalDiv
    (polarCxxIntervalMul
      (polarCxxIntervalSub ⟨2000000,2000000⟩ crossing) frame.advance)
    frame.vertical

def polarCxxEndpointMagnitude (interval : PolarCxxInterval) : ℤ :=
  max (abs interval.lo) (abs interval.hi)

def polarCxxRadius (first second : PolarCxxInterval) : ℤ :=
  polarCxxUp (polarCxxEndpointMagnitude first+polarCxxEndpointMagnitude second) 2

/-- Integer interval transcription of C++ `support_bounds`. `twiceWeight/2`
is exactly representable at the millionth scale for every integer input. -/
def polarCxxSupportBounds (frame : PolarCxxLowPolarPlacementFrame)
    (twiceWeight : ℤ) : PolarCxxPlacementSupport :=
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let two : PolarCxxInterval := ⟨2000000,2000000⟩
  let four : PolarCxxInterval := ⟨4000000,4000000⟩
  let weight : PolarCxxInterval := ⟨twiceWeight*500000,twiceWeight*500000⟩
  let ratio := polarCxxIntervalDiv frame.pitch frame.vertical
  let drift := polarCxxIntervalMul weight ratio
  let combined0 := polarCxxIntervalAdd frame.crossing0
    (polarCxxIntervalMul weight frame.level0)
  let combined1 := polarCxxIntervalAdd frame.crossing1
    (polarCxxIntervalMul weight frame.level1)
  let minimum := polarCxxIntervalAdd
    (polarCxxIntervalSub four
      (polarCxxIntervalDiv frame.vertical frame.advance))
    (polarCxxIntervalMul weight
      (polarCxxIntervalSub one (polarCxxIntervalDiv
        (polarCxxIntervalMul two frame.pitch) frame.vertical)))
  let rising := polarCxxIntervalSub one drift
  let excursion := polarCxxRadius combined0 combined1
  ⟨twiceWeight,
    minimum.lo+min 0 rising.lo-excursion,
    (polarCxxIntervalAdd weight (polarCxxIntervalMul two drift)).hi+
      max 0 (-rising.lo)+excursion⟩

structure PolarCxxSupportVertexQuad where
  v00 : PolarCxxInterval × PolarCxxInterval
  v01 : PolarCxxInterval × PolarCxxInterval
  v10 : PolarCxxInterval × PolarCxxInterval
  v11 : PolarCxxInterval × PolarCxxInterval

/-- The four outward interval vertices for the lower x-wall support in
`wall_support_strips`. -/
def polarCxxLowWallSupportVertices (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ : ℤ) : PolarCxxSupportVertexQuad :=
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let two : PolarCxxInterval := ⟨2000000,2000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let zero : PolarCxxInterval := ⟨0,0⟩
  let lowY : PolarCxxInterval := ⟨lowerY,lowerY⟩
  let wallZ : PolarCxxInterval := ⟨lowerZ,lowerZ⟩
  let highZ : PolarCxxInterval := ⟨upperZ,upperZ⟩
  let q := polarCxxIntervalDiv frame.pitch frame.vertical
  let lowShift := polarCxxIntervalMul q (polarCxxIntervalSub three lowY)
  ⟨(polarCxxIntervalSub lowY one,polarCxxIntervalAdd wallZ lowShift),
    (polarCxxIntervalSub lowY one,polarCxxIntervalAdd highZ lowShift),
    (zero,polarCxxIntervalAdd wallZ (polarCxxIntervalMul two q)),
    (zero,polarCxxIntervalAdd highZ (polarCxxIntervalMul two q))⟩

/-- The four outward interval vertices for the upper z-wall support in
`wall_support_strips`, in the C++ source-array order. -/
def polarCxxUpperWallSupportVertices (frame : PolarCxxLowPolarPlacementFrame)
    (upperX upperY : ℤ) : PolarCxxSupportVertexQuad :=
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let five : PolarCxxInterval := ⟨5000000,5000000⟩
  let upperXI : PolarCxxInterval := ⟨upperX,upperX⟩
  let upperYI : PolarCxxInterval := ⟨upperY,upperY⟩
  let q := polarCxxIntervalDiv frame.pitch frame.vertical
  let width := polarCxxIntervalDiv frame.vertical frame.advance
  let upperCorner := fun x y =>
    (polarCxxIntervalSub (polarCxxIntervalSub y one)
       (polarCxxIntervalMul width x),
     polarCxxIntervalAdd one
       (polarCxxIntervalMul q (polarCxxIntervalSub three y)))
  ⟨upperCorner upperXI five,upperCorner one five,
    upperCorner upperXI upperYI,upperCorner one upperYI⟩

/-- The four outward interval vertices for the `z=0` support in
`wall_support_strips`. -/
def polarCxxFloorSupportVertices (frame : PolarCxxLowPolarPlacementFrame)
    (floorY : ℤ) : PolarCxxSupportVertexQuad :=
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let five : PolarCxxInterval := ⟨5000000,5000000⟩
  let height : PolarCxxInterval := ⟨floorY,floorY⟩
  let q := polarCxxIntervalDiv frame.pitch frame.vertical
  let width := polarCxxIntervalDiv frame.vertical frame.advance
  let bottom := polarCxxIntervalSub height one
  let zAtLow := polarCxxIntervalMul q (polarCxxIntervalSub three height)
  let zAtHigh := polarCxxIntervalNeg (polarCxxIntervalMul three q)
  ⟨(polarCxxIntervalSub bottom width,zAtLow),(bottom,zAtLow),
    (polarCxxIntervalSub five width,zAtHigh),(five,zAtHigh)⟩

def polarCxxIntersectSupportHullsWithReach
    (low high floor : PolarCxxInterval) (reach : ℤ) : PolarCxxInterval :=
  ⟨max (max low.lo high.lo) floor.lo-reach,
    min (min low.hi high.hi) floor.hi+reach⟩

def polarCxxIntersectTwoSupportHullsWithReach
    (low high : PolarCxxInterval) (reach : ℤ) : PolarCxxInterval :=
  ⟨max low.lo high.lo-reach,min low.hi high.hi+reach⟩

def polarCxxWallSupportReach (frame : PolarCxxLowPolarPlacementFrame)
    (dirCross dirLevel : ℤ) : ℤ :=
  let a : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let b : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  polarCxxRadius
    (polarCxxIntervalAdd (polarCxxIntervalMul a frame.crossing0)
      (polarCxxIntervalMul b frame.level0))
    (polarCxxIntervalAdd (polarCxxIntervalMul a frame.crossing1)
      (polarCxxIntervalMul b frame.level1))

/-- Lean transcription of the `PlacementStrip` assembled from the low-wall,
upper-wall, and floor-support vertex arrays in `wall_support_strips`. This
variant includes the floor range and is used when `zero_support_y>0`. -/
def polarCxxWallSupportStripWithFloor
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY floorY dirCross dirLevel : ℤ) :
    PolarCxxPlacementStrip :=
  let a : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let b : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let lowVertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  let highVertices := polarCxxUpperWallSupportVertices frame upperX upperY
  let floorVertices := polarCxxFloorSupportVertices frame floorY
  let lowHull := polarCxxSupportVerticesHull4 a b
    lowVertices.v00 lowVertices.v01 lowVertices.v10 lowVertices.v11
  let highHull := polarCxxSupportVerticesHull4 a b
    highVertices.v00 highVertices.v01 highVertices.v10 highVertices.v11
  let floorHull := polarCxxSupportVerticesHull4 a b
    floorVertices.v00 floorVertices.v01 floorVertices.v10 floorVertices.v11
  let reach := polarCxxWallSupportReach frame dirCross dirLevel
  ⟨a,b,polarCxxIntersectSupportHullsWithReach lowHull highHull floorHull reach⟩

/-- Strip construction for the C++ `zero_support_y=0` branch, which intersects
only the lower-wall and upper-wall support hulls. -/
def polarCxxWallSupportStripWithoutFloor
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY dirCross dirLevel : ℤ) :
    PolarCxxPlacementStrip :=
  let a : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let b : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let lowVertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  let highVertices := polarCxxUpperWallSupportVertices frame upperX upperY
  let lowHull := polarCxxSupportVerticesHull4 a b
    lowVertices.v00 lowVertices.v01 lowVertices.v10 lowVertices.v11
  let highHull := polarCxxSupportVerticesHull4 a b
    highVertices.v00 highVertices.v01 highVertices.v10 highVertices.v11
  let reach := polarCxxWallSupportReach frame dirCross dirLevel
  ⟨a,b,polarCxxIntersectTwoSupportHullsWithReach lowHull highHull reach⟩

private theorem real_min_zero_scaled (x : ℝ) :
    min (0:ℝ) x / 1000000 = min (0:ℝ) (x/1000000) := by
  by_cases hx : 0≤x
  · have hscaled : 0≤x/1000000 := div_nonneg hx (by norm_num)
    rw [min_eq_left hx, min_eq_left hscaled]
    norm_num
  · have hx' : x≤0 := le_of_not_ge hx
    have hscaled : x/1000000≤0 := div_nonpos_of_nonpos_of_nonneg hx' (by norm_num)
    rw [min_eq_right hx', min_eq_right hscaled]

private theorem real_max_zero_neg_scaled (x : ℝ) :
    max (0:ℝ) (-x) / 1000000 = max (0:ℝ) (-x/1000000) := by
  by_cases hx : 0≤-x
  · have hscaled : 0≤-x/1000000 := div_nonneg hx (by norm_num)
    rw [max_eq_right hx, max_eq_right hscaled]
  · have hx' : -x≤0 := le_of_not_ge hx
    have hscaled : -x/1000000≤0 := div_nonpos_of_nonpos_of_nonneg hx' (by norm_num)
    rw [max_eq_left hx', max_eq_left hscaled]
    norm_num

private theorem polarCxxIntMaxScaledCast (a b : ℤ) :
    ((max a b : ℤ) : ℝ)/1000000 =
      max ((a:ℝ)/1000000) ((b:ℝ)/1000000) := by
  rw [Int.cast_max]
  exact (max_div_div_right (by norm_num : (0:ℝ)≤1000000)
    (a:ℝ) (b:ℝ)).symm

private theorem polarCxxIntMinScaledCast (a b : ℤ) :
    ((min a b : ℤ) : ℝ)/1000000 =
      min ((a:ℝ)/1000000) ((b:ℝ)/1000000) := by
  rw [Int.cast_min]
  exact (min_div_div_right (by norm_num : (0:ℝ)≤1000000)
    (a:ℝ) (b:ℝ)).symm

/-- Intersecting the low/high/floor support hulls and then expanding once by
the common transverse radius preserves any placement lying in each expanded
support interval. -/
theorem polarCxxIntersectSupportHullsWithReach_contains
    (low high floor : PolarCxxInterval) (reach : ℤ)
    (expansion value : ℝ)
    (hExpansion : expansion≤(reach:ℝ)/1000000)
    (hLow : (low.lo:ℝ)/1000000-expansion≤value ∧
      value≤(low.hi:ℝ)/1000000+expansion)
    (hHigh : (high.lo:ℝ)/1000000-expansion≤value ∧
      value≤(high.hi:ℝ)/1000000+expansion)
    (hFloor : (floor.lo:ℝ)/1000000-expansion≤value ∧
      value≤(floor.hi:ℝ)/1000000+expansion) :
    polarCxxContains (polarCxxIntersectSupportHullsWithReach low high floor reach) value := by
  let lowLo : ℝ := (low.lo:ℝ)/1000000
  let highLo : ℝ := (high.lo:ℝ)/1000000
  let floorLo : ℝ := (floor.lo:ℝ)/1000000
  let lowHi : ℝ := (low.hi:ℝ)/1000000
  let highHi : ℝ := (high.hi:ℝ)/1000000
  let floorHi : ℝ := (floor.hi:ℝ)/1000000
  let reachReal : ℝ := (reach:ℝ)/1000000
  have hLoMax :
      ((max (max low.lo high.lo) floor.lo:ℤ):ℝ)/1000000=
        max (max lowLo highLo) floorLo := by
    rw [polarCxxIntMaxScaledCast,polarCxxIntMaxScaledCast]
  have hHiMin :
      ((min (min low.hi high.hi) floor.hi:ℤ):ℝ)/1000000=
        min (min lowHi highHi) floorHi := by
    rw [polarCxxIntMinScaledCast,polarCxxIntMinScaledCast]
  have hOutLo :
      (((max (max low.lo high.lo) floor.lo-reach:ℤ):ℝ)/1000000)=
        max (max lowLo highLo) floorLo-reachReal := by
    calc
      _ = ((max (max low.lo high.lo) floor.lo:ℤ):ℝ)/1000000-
          (reach:ℝ)/1000000 := by push_cast; ring
      _ = max (max lowLo highLo) floorLo-reachReal := by rw [hLoMax]
  have hOutHi :
      (((min (min low.hi high.hi) floor.hi+reach:ℤ):ℝ)/1000000)=
        min (min lowHi highHi) floorHi+reachReal := by
    calc
      _ = ((min (min low.hi high.hi) floor.hi:ℤ):ℝ)/1000000+
          (reach:ℝ)/1000000 := by push_cast; ring
      _ = min (min lowHi highHi) floorHi+reachReal := by rw [hHiMin]
  have hLowLe : lowLo≤value+reachReal := by
    dsimp [lowLo,reachReal]
    linarith [hLow.1,hExpansion]
  have hHighLe : highLo≤value+reachReal := by
    dsimp [highLo,reachReal]
    linarith [hHigh.1,hExpansion]
  have hFloorLe : floorLo≤value+reachReal := by
    dsimp [floorLo,reachReal]
    linarith [hFloor.1,hExpansion]
  have hMax12 : max lowLo highLo≤value+reachReal := max_le hLowLe hHighLe
  have hMax123 : max (max lowLo highLo) floorLo≤value+reachReal :=
    max_le hMax12 hFloorLe
  have hMinLe : value-reachReal≤lowHi := by
    dsimp [lowHi,reachReal]
    linarith [hLow.2,hExpansion]
  have hMinHe : value-reachReal≤highHi := by
    dsimp [highHi,reachReal]
    linarith [hHigh.2,hExpansion]
  have hMinFl : value-reachReal≤floorHi := by
    dsimp [floorHi,reachReal]
    linarith [hFloor.2,hExpansion]
  have hMin12 : value-reachReal≤min lowHi highHi := le_min hMinLe hMinHe
  have hMin123 : value-reachReal≤min (min lowHi highHi) floorHi :=
    le_min hMin12 hMinFl
  change ((polarCxxIntersectSupportHullsWithReach low high floor reach).lo:ℝ)/1000000≤value ∧
    value≤((polarCxxIntersectSupportHullsWithReach low high floor reach).hi:ℝ)/1000000
  rw [polarCxxIntersectSupportHullsWithReach,hOutLo,hOutHi]
  constructor <;> linarith

theorem polarCxxIntersectTwoSupportHullsWithReach_contains
    (low high : PolarCxxInterval) (reach : ℤ)
    (expansion value : ℝ)
    (hExpansion : expansion≤(reach:ℝ)/1000000)
    (hLow : (low.lo:ℝ)/1000000-expansion≤value ∧
      value≤(low.hi:ℝ)/1000000+expansion)
    (hHigh : (high.lo:ℝ)/1000000-expansion≤value ∧
      value≤(high.hi:ℝ)/1000000+expansion) :
    polarCxxContains (polarCxxIntersectTwoSupportHullsWithReach low high reach) value := by
  let lowLo : ℝ := (low.lo:ℝ)/1000000
  let highLo : ℝ := (high.lo:ℝ)/1000000
  let lowHi : ℝ := (low.hi:ℝ)/1000000
  let highHi : ℝ := (high.hi:ℝ)/1000000
  let reachReal : ℝ := (reach:ℝ)/1000000
  have hLoMax :
      ((max low.lo high.lo:ℤ):ℝ)/1000000=max lowLo highLo := by
    rw [polarCxxIntMaxScaledCast]
  have hHiMin :
      ((min low.hi high.hi:ℤ):ℝ)/1000000=min lowHi highHi := by
    rw [polarCxxIntMinScaledCast]
  have hOutLo :
      ((max low.lo high.lo-reach:ℤ):ℝ)/1000000=max lowLo highLo-reachReal := by
    calc
      _ = ((max low.lo high.lo:ℤ):ℝ)/1000000-(reach:ℝ)/1000000 := by push_cast; ring
      _ = _ := by rw [hLoMax]
  have hOutHi :
      ((min low.hi high.hi+reach:ℤ):ℝ)/1000000=min lowHi highHi+reachReal := by
    calc
      _ = ((min low.hi high.hi:ℤ):ℝ)/1000000+(reach:ℝ)/1000000 := by push_cast; ring
      _ = _ := by rw [hHiMin]
  have hLowLe : lowLo≤value+reachReal := by
    dsimp [lowLo,reachReal]
    linarith [hLow.1,hExpansion]
  have hHighLe : highLo≤value+reachReal := by
    dsimp [highLo,reachReal]
    linarith [hHigh.1,hExpansion]
  have hMax : max lowLo highLo≤value+reachReal := max_le hLowLe hHighLe
  have hLowHi : value-reachReal≤lowHi := by
    dsimp [lowHi,reachReal]
    linarith [hLow.2,hExpansion]
  have hHighHi : value-reachReal≤highHi := by
    dsimp [highHi,reachReal]
    linarith [hHigh.2,hExpansion]
  have hMin : value-reachReal≤min lowHi highHi := le_min hLowHi hHighHi
  change ((polarCxxIntersectTwoSupportHullsWithReach low high reach).lo:ℝ)/1000000≤value ∧
    value≤((polarCxxIntersectTwoSupportHullsWithReach low high reach).hi:ℝ)/1000000
  rw [polarCxxIntersectTwoSupportHullsWithReach,hOutLo,hOutHi]
  constructor <;> linarith

theorem polarCxxWallSupportStripWithoutFloor_pointwise_of_hull_bounds
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY dirCross dirLevel : ℤ)
    (lowHull highHull : PolarCxxInterval) (reach : ℤ)
    (tau zeta expansion : ℝ)
    (hstrip : polarCxxWallSupportStripWithoutFloor frame lowerY lowerZ upperZ
      upperX upperY dirCross dirLevel =
      ⟨⟨dirCross,dirCross⟩,⟨dirLevel,dirLevel⟩,
        polarCxxIntersectTwoSupportHullsWithReach lowHull highHull reach⟩)
    (hExpansion : expansion≤(reach:ℝ)/1000000)
    (hLow : (lowHull.lo:ℝ)/1000000-expansion≤
        (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (lowHull.hi:ℝ)/1000000+expansion)
    (hHigh : (highHull.lo:ℝ)/1000000-expansion≤
        (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (highHull.hi:ℝ)/1000000+expansion) :
    polarCxxPlacementStripPointwise tau zeta
      (polarCxxWallSupportStripWithoutFloor frame lowerY lowerZ upperZ
        upperX upperY dirCross dirLevel) := by
  have hrange := polarCxxIntersectTwoSupportHullsWithReach_contains
    lowHull highHull reach expansion
    ((dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta)
    hExpansion hLow hHigh
  rw [hstrip]
  simpa [polarCxxPlacementStripPointwise] using hrange

/-- Compose the three contact-class support intervals and the common rounded
radius into the pointwise strip condition consumed by placement pruning. -/
theorem polarCxxWallSupportStripWithFloor_pointwise_of_hull_bounds
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY floorY dirCross dirLevel : ℤ)
    (lowHull highHull floorHull : PolarCxxInterval) (reach : ℤ)
    (tau zeta expansion : ℝ)
    (hstrip : polarCxxWallSupportStripWithFloor frame lowerY lowerZ upperZ
      upperX upperY floorY dirCross dirLevel =
      ⟨⟨dirCross,dirCross⟩,⟨dirLevel,dirLevel⟩,
        polarCxxIntersectSupportHullsWithReach lowHull highHull floorHull reach⟩)
    (hExpansion : expansion≤(reach:ℝ)/1000000)
    (hLow : (lowHull.lo:ℝ)/1000000-expansion≤
        (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (lowHull.hi:ℝ)/1000000+expansion)
    (hHigh : (highHull.lo:ℝ)/1000000-expansion≤
        (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (highHull.hi:ℝ)/1000000+expansion)
    (hFloor : (floorHull.lo:ℝ)/1000000-expansion≤
        (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (floorHull.hi:ℝ)/1000000+expansion) :
    polarCxxPlacementStripPointwise tau zeta
      (polarCxxWallSupportStripWithFloor frame lowerY lowerZ upperZ
        upperX upperY floorY dirCross dirLevel) := by
  have hrange := polarCxxIntersectSupportHullsWithReach_contains
    lowHull highHull floorHull reach
    expansion ((dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta)
    hExpansion hLow hHigh hFloor
  rw [hstrip]
  simpa [polarCxxPlacementStripPointwise] using hrange

def polarCxxAllPlacements (frame : PolarCxxLowPolarPlacementFrame) :
    PolarCxxPlacementBox :=
  let crossingRadius := polarCxxRadius frame.crossing0 frame.crossing1
  let levelRadius := polarCxxRadius frame.level0 frame.level1 +
    polarCxxEndpointMagnitude
      (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
        frame.vertical)
  ⟨⟨4000000-(polarCxxIntervalDiv frame.vertical frame.advance).hi-crossingRadius,
      crossingRadius⟩,
    ⟨1000000-levelRadius,levelRadius⟩⟩

structure PolarCxxRealLowPolarPlacementFrame where
  row0 : PolarCxxRealRow
  row1 : PolarCxxRealRow
  crossing0 : ℝ
  crossing1 : ℝ
  level0 : ℝ
  level1 : ℝ

noncomputable def polarCxxRealLowPolarPlacementFrame (advance pitch vertical : ℝ) :
    PolarCxxRealLowPolarPlacementFrame :=
  let rows := polarCxxRealLowPolarRows advance pitch vertical
  let width := vertical/advance
  let slope := pitch/vertical
  ⟨rows.1,rows.2,
    rows.1.y-width*rows.1.x,rows.2.y-width*rows.2.x,
    rows.1.z-slope*rows.1.y,rows.2.z-slope*rows.2.y⟩

theorem polar_bounds_min_abs_le_abs {lo hi : ℤ} {x : ℝ}
    (hordered : lo ≤ hi) (hlo : (lo : ℝ)/1000000 ≤ x)
    (hhi : x ≤ (hi : ℝ)/1000000) :
    (polarBoundsMinAbs lo hi : ℝ)/1000000 ≤ |x| := by
  by_cases hlo0 : 0 ≤ lo
  · have hnegHi : -hi ≤ 0 := by omega
    have hmax : max lo (-hi) = lo := max_eq_left (by omega)
    have hmin : polarBoundsMinAbs lo hi = lo := by
      unfold polarBoundsMinAbs
      rw [hmax, max_eq_right hlo0]
    rw [hmin]
    have hx0 : 0 ≤ x := by
      have hloR : 0 ≤ (lo : ℝ) := by exact_mod_cast hlo0
      linarith
    rw [abs_of_nonneg hx0]
    exact hlo
  · by_cases hhi0 : hi ≤ 0
    · have hnegHi : 0 ≤ -hi := by omega
      have hmax : max lo (-hi) = -hi := max_eq_right (by omega)
      have hmin : polarBoundsMinAbs lo hi = -hi := by
        unfold polarBoundsMinAbs
        rw [hmax, max_eq_right hnegHi]
      rw [hmin]
      have hx0 : x ≤ 0 := by
        have hhiR : (hi : ℝ) ≤ 0 := by exact_mod_cast hhi0
        linarith
      rw [abs_of_nonpos hx0]
      have hhiNeg : (-(hi : ℝ))/1000000 ≤ -x := by linarith
      exact hhiNeg
    · have hloNeg : lo < 0 := by omega
      have hhiPos : 0 < hi := by omega
      have hmax : max lo (-hi) ≤ 0 := by
        apply max_le
        · exact le_of_lt hloNeg
        · omega
      have hmin : polarBoundsMinAbs lo hi = 0 := by
        unfold polarBoundsMinAbs
        rw [max_eq_left hmax]
      rw [hmin]
      norm_num

theorem polar_bounds_max_abs_ge_abs {lo hi : ℤ} {x : ℝ}
    (hlo : (lo : ℝ)/1000000 ≤ x) (hhi : x ≤ (hi : ℝ)/1000000) :
    |x| ≤ (polarBoundsMaxAbs lo hi : ℝ)/1000000 := by
  have hcast : (polarBoundsMaxAbs lo hi : ℝ) =
      max |(lo : ℝ)| |(hi : ℝ)| := by simp [polarBoundsMaxAbs]
  rw [hcast]
  apply (abs_le).2
  constructor
  · have hloAbs : -|(lo : ℝ)| ≤ (lo : ℝ) :=
      (abs_le.mp (le_rfl : |(lo : ℝ)| ≤ |(lo : ℝ)|)).1
    have hmaxLo : |(lo : ℝ)| ≤ max |(lo : ℝ)| |(hi : ℝ)| := le_max_left _ _
    have hscaled : -(max |(lo : ℝ)| |(hi : ℝ)| / 1000000) ≤
        (lo : ℝ)/1000000 := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact hscaled.trans hlo
  · have hhiAbs : (hi : ℝ) ≤ |(hi : ℝ)| :=
      (abs_le.mp (le_rfl : |(hi : ℝ)| ≤ |(hi : ℝ)|)).2
    have hmaxHi : |(hi : ℝ)| ≤ max |(lo : ℝ)| |(hi : ℝ)| := le_max_right _ _
    have hscaled : (hi : ℝ)/1000000 ≤
        max |(lo : ℝ)| |(hi : ℝ)| / 1000000 := by linarith
    exact hhi.trans hscaled

theorem polarCxxEndpointMagnitude_ge_abs
    (interval : PolarCxxInterval) (value : ℝ)
    (hvalue : polarCxxContains interval value) :
    |value| ≤ (polarCxxEndpointMagnitude interval : ℝ)/1000000 := by
  simpa [polarCxxEndpointMagnitude,polarBoundsMaxAbs,polarCxxContains] using
    polar_bounds_max_abs_ge_abs hvalue.1 hvalue.2

theorem polarCxxRadius_ge_half_abs_sum
    (first second : PolarCxxInterval) (x y : ℝ)
    (hfirst : polarCxxContains first x) (hsecond : polarCxxContains second y) :
    (|x|+|y|)/2 ≤ (polarCxxRadius first second : ℝ)/1000000 := by
  have hfirstAbs := polarCxxEndpointMagnitude_ge_abs first x hfirst
  have hsecondAbs := polarCxxEndpointMagnitude_ge_abs second y hsecond
  have hrounded := polar_cxx_up_upper_all
    (polarCxxEndpointMagnitude first+polarCxxEndpointMagnitude second) 2 (by norm_num)
  have hroundedReal :
      (polarCxxEndpointMagnitude first : ℝ)+polarCxxEndpointMagnitude second ≤
        2*(polarCxxRadius first second : ℝ) := by
    exact_mod_cast hrounded
  have hsum : (|x|+|y|)/2 ≤
      ((polarCxxEndpointMagnitude first : ℝ)+polarCxxEndpointMagnitude second)/2000000 := by
    have := add_le_add hfirstAbs hsecondAbs
    linarith
  have hround :
      ((polarCxxEndpointMagnitude first : ℝ)+polarCxxEndpointMagnitude second)/2000000 ≤
        (polarCxxRadius first second : ℝ)/1000000 := by
    have hcast := hroundedReal
    have hscale : (0:ℝ)<1000000 := by norm_num
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2000000) hscale).2
    nlinarith [hcast]
  exact hsum.trans hround

theorem polarCxxWallSupportReach_sound
    (frame : PolarCxxLowPolarPlacementFrame) (dirCross dirLevel : ℤ)
    (alpha beta gτ0 gτ1 gζ0 gζ1 : ℝ)
    (hcross0 : polarCxxContains frame.crossing0 gτ0)
    (hcross1 : polarCxxContains frame.crossing1 gτ1)
    (hlevel0 : polarCxxContains frame.level0 gζ0)
    (hlevel1 : polarCxxContains frame.level1 gζ1)
    (halpha : alpha=(dirCross:ℝ)/1000000)
    (hbeta : beta=(dirLevel:ℝ)/1000000) :
    (|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 ≤
      (polarCxxWallSupportReach frame dirCross dirLevel:ℝ)/1000000 := by
  let a : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let b : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  have ha : polarCxxContains a alpha := by
    simp [polarCxxContains,a,halpha]
  have hb : polarCxxContains b beta := by
    simp [polarCxxContains,b,hbeta]
  have hcombined0 := polarCxxIntervalAdd_sound
    (polarCxxIntervalMul a frame.crossing0)
    (polarCxxIntervalMul b frame.level0)
    (alpha*gτ0) (beta*gζ0)
    (polarCxxIntervalMul_sound a frame.crossing0 alpha gτ0 ha hcross0)
    (polarCxxIntervalMul_sound b frame.level0 beta gζ0 hb hlevel0)
  have hcombined1 := polarCxxIntervalAdd_sound
    (polarCxxIntervalMul a frame.crossing1)
    (polarCxxIntervalMul b frame.level1)
    (alpha*gτ1) (beta*gζ1)
    (polarCxxIntervalMul_sound a frame.crossing1 alpha gτ1 ha hcross1)
    (polarCxxIntervalMul_sound b frame.level1 beta gζ1 hb hlevel1)
  simpa [polarCxxWallSupportReach,a,b,halpha,hbeta] using
    polarCxxRadius_ge_half_abs_sum
      (polarCxxIntervalAdd (polarCxxIntervalMul a frame.crossing0)
        (polarCxxIntervalMul b frame.level0))
      (polarCxxIntervalAdd (polarCxxIntervalMul a frame.crossing1)
        (polarCxxIntervalMul b frame.level1))
      (alpha*gτ0+beta*gζ0) (alpha*gτ1+beta*gζ1) hcombined0 hcombined1

theorem polarCxxAllPlacements_contains_supported_translation
    (frame : PolarCxxLowPolarPlacementFrame)
    (u k p tauGrad0 tauGrad1 zetaGrad0 zetaGrad1 tau0 zeta0 : ℝ)
    (hu : polarCxxContains frame.advance u)
    (hk : polarCxxContains frame.vertical k)
    (hp : polarCxxContains frame.pitch p)
    (hTau0 : polarCxxContains frame.crossing0 tauGrad0)
    (hTau1 : polarCxxContains frame.crossing1 tauGrad1)
    (hZeta0 : polarCxxContains frame.level0 zetaGrad0)
    (hZeta1 : polarCxxContains frame.level1 zetaGrad1)
    (hadvancePos : 0 < frame.advance.lo) (hverticalPos : 0 < frame.vertical.lo)
    (htauLo : 4-k/u-(|tauGrad0|+|tauGrad1|)/2 ≤ tau0)
    (htauHi : tau0 ≤ (|tauGrad0|+|tauGrad1|)/2)
    (hzetaLo : 1-(|zetaGrad0|+|zetaGrad1|)/2-3*|p/k| ≤ zeta0)
    (hzetaHi : zeta0 ≤ (|zetaGrad0|+|zetaGrad1|)/2+3*|p/k|) :
    polarCxxContains (polarCxxAllPlacements frame).crossing tau0 ∧
      polarCxxContains (polarCxxAllPlacements frame).level zeta0 := by
  let ratio := polarCxxIntervalDiv frame.vertical frame.advance
  let crossingRadius := polarCxxRadius frame.crossing0 frame.crossing1
  let levelRadius := polarCxxRadius frame.level0 frame.level1+
    polarCxxEndpointMagnitude
      (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
        frame.vertical)
  have hratio := polarCxxIntervalDiv_sound frame.vertical frame.advance k u
    hk hu hadvancePos
  have hcrossRadius := polarCxxRadius_ge_half_abs_sum
    frame.crossing0 frame.crossing1 tauGrad0 tauGrad1 hTau0 hTau1
  have hlevelRadiusBase := polarCxxRadius_ge_half_abs_sum
    frame.level0 frame.level1 zetaGrad0 zetaGrad1 hZeta0 hZeta1
  have hthree : polarCxxContains ⟨3000000,3000000⟩ 3 := by
    norm_num [polarCxxContains]
  have hthreePitch := polarCxxIntervalMul_sound ⟨3000000,3000000⟩ frame.pitch
    3 p hthree hp
  have hdrift := polarCxxIntervalDiv_sound
    (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch) frame.vertical
    (3*p) k hthreePitch hk hverticalPos
  have hkPos : 0 < k := by
    have hscaled : 0 < (frame.vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    linarith [hk.1]
  have hAbsPOverK : |p/k|=|p|/k := by
    rw [abs_div,abs_of_pos hkPos]
  have hAbsThree : |(3:ℝ)*p/k| = 3*|p/k| := by
    calc
      |(3:ℝ)*p/k| = |3*p|/k := by rw [abs_div,abs_of_pos hkPos]
      _ = (3*|p|)/k := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      _ = 3*(|p|/k) := by ring
      _ = 3*|p/k| := by rw [hAbsPOverK]
  have hdriftAbs := polarCxxEndpointMagnitude_ge_abs
    (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
      frame.vertical) ((3:ℝ)*p/k) hdrift
  have hlevelRadiusBound :
      (|zetaGrad0|+|zetaGrad1|)/2+3*|p/k| ≤ (levelRadius:ℝ)/1000000 := by
    dsimp [levelRadius]
    rw [Int.cast_add]
    have hsum := add_le_add hlevelRadiusBase hdriftAbs
    rw [hAbsThree] at hsum
    calc
      _ ≤ (polarCxxRadius frame.level0 frame.level1 : ℝ)/1000000 +
          (polarCxxEndpointMagnitude
            (polarCxxIntervalDiv
              (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch) frame.vertical) : ℝ)/1000000 := hsum
      _ = _ := by ring
  have hCrossLoFormula :
      ((polarCxxAllPlacements frame).crossing.lo:ℝ)/1000000 =
        4-(ratio.hi:ℝ)/1000000-(crossingRadius:ℝ)/1000000 := by
    change ((4000000-(polarCxxIntervalDiv frame.vertical frame.advance).hi-
      polarCxxRadius frame.crossing0 frame.crossing1 : ℤ) : ℝ)/1000000 = _
    push_cast
    ring
  have hCrossHiFormula :
      ((polarCxxAllPlacements frame).crossing.hi:ℝ)/1000000 =
        (crossingRadius:ℝ)/1000000 := by
    change ((polarCxxRadius frame.crossing0 frame.crossing1:ℤ):ℝ)/1000000 = _
    rfl
  have hLevelLoFormula :
      ((polarCxxAllPlacements frame).level.lo:ℝ)/1000000 =
        1-(levelRadius:ℝ)/1000000 := by
    change ((1000000-levelRadius:ℤ):ℝ)/1000000 = _
    push_cast
    ring
  have hLevelHiFormula :
      ((polarCxxAllPlacements frame).level.hi:ℝ)/1000000 =
        (levelRadius:ℝ)/1000000 := by
    change ((levelRadius:ℤ):ℝ)/1000000 = _
    rfl
  constructor
  · constructor
    · rw [hCrossLoFormula]
      linarith [hratio.2,hcrossRadius,htauLo]
    · rw [hCrossHiFormula]
      exact htauHi.trans hcrossRadius
  · constructor
    · rw [hLevelLoFormula]
      linarith [hlevelRadiusBound,hzetaLo]
    · rw [hLevelHiFormula]
      exact hzetaHi.trans hlevelRadiusBound

theorem polarCxxAffineSquareOffset_bound
    (g0 g1 v0 v1 : ℝ)
    (hv0 : -1/2≤v0 ∧ v0≤1/2) (hv1 : -1/2≤v1 ∧ v1≤1/2) :
    |g0*v0+g1*v1|≤(|g0|+|g1|)/2 := by
  have hv0' : -(1/2:ℝ)≤v0 ∧ v0≤1/2 := by
    constructor <;> nlinarith [hv0.1,hv0.2]
  have hv1' : -(1/2:ℝ)≤v1 ∧ v1≤1/2 := by
    constructor <;> nlinarith [hv1.1,hv1.2]
  have hv0Abs : |v0|≤1/2 := abs_le.mpr hv0'
  have hv1Abs : |v1|≤1/2 := abs_le.mpr hv1'
  have h0 : |g0*v0|≤|g0|/2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hv0Abs (abs_nonneg g0)
    nlinarith
  have h1 : |g1*v1|≤|g1|/2 := by
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hv1Abs (abs_nonneg g1)
    nlinarith
  calc
    |g0*v0+g1*v1|≤|g0*v0|+|g1*v1| := abs_add_le _ _
    _ ≤ (|g0|+|g1|)/2 := by linarith [h0,h1]

/-- For a linear functional on a rectangle, bounds at its four corners bound
the whole rectangle. The extremizing corner depends on the signs of the two
coefficients. -/
theorem polarCxxRectangleCornerBounds
    (lower upper a b c xLo xHi yLo yHi x y : ℝ)
    (hxLo : xLo≤x) (hxHi : x≤xHi) (hyLo : yLo≤y) (hyHi : y≤yHi)
    (h00Lo : lower≤a*xLo+b*yLo+c) (h00Hi : a*xLo+b*yLo+c≤upper)
    (h01Lo : lower≤a*xLo+b*yHi+c) (h01Hi : a*xLo+b*yHi+c≤upper)
    (h10Lo : lower≤a*xHi+b*yLo+c) (h10Hi : a*xHi+b*yLo+c≤upper)
    (h11Lo : lower≤a*xHi+b*yHi+c) (h11Hi : a*xHi+b*yHi+c≤upper) :
    lower≤a*x+b*y+c ∧ a*x+b*y+c≤upper := by
  by_cases ha : 0≤a
  · by_cases hb : 0≤b
    · have haxLo := mul_le_mul_of_nonneg_left hxLo ha
      have haxHi := mul_le_mul_of_nonneg_left hxHi ha
      have hbyLo := mul_le_mul_of_nonneg_left hyLo hb
      have hbyHi := mul_le_mul_of_nonneg_left hyHi hb
      constructor
      · calc
          lower≤a*xLo+b*yLo+c := h00Lo
          _≤a*x+b*y+c := by linarith
      · calc
          a*x+b*y+c≤a*xHi+b*yHi+c := by linarith
          _≤upper := h11Hi
    · have hb' : b≤0 := le_of_not_ge hb
      have haxLo := mul_le_mul_of_nonneg_left hxLo ha
      have haxHi := mul_le_mul_of_nonneg_left hxHi ha
      have hbyLo := mul_le_mul_of_nonpos_left hyLo hb'
      have hbyHi := mul_le_mul_of_nonpos_left hyHi hb'
      constructor
      · calc
          lower≤a*xLo+b*yHi+c := h01Lo
          _≤a*x+b*y+c := by linarith
      · calc
          a*x+b*y+c≤a*xHi+b*yLo+c := by linarith
          _≤upper := h10Hi
  · have ha' : a≤0 := le_of_not_ge ha
    by_cases hb : 0≤b
    · have haxLo := mul_le_mul_of_nonpos_left hxLo ha'
      have haxHi := mul_le_mul_of_nonpos_left hxHi ha'
      have hbyLo := mul_le_mul_of_nonneg_left hyLo hb
      have hbyHi := mul_le_mul_of_nonneg_left hyHi hb
      constructor
      · calc
          lower≤a*xHi+b*yLo+c := h10Lo
          _≤a*x+b*y+c := by linarith
      · calc
          a*x+b*y+c≤a*xLo+b*yHi+c := by linarith
          _≤upper := h01Hi
    · have hb' : b≤0 := le_of_not_ge hb
      have haxLo := mul_le_mul_of_nonpos_left hxLo ha'
      have haxHi := mul_le_mul_of_nonpos_left hxHi ha'
      have hbyLo := mul_le_mul_of_nonpos_left hyLo hb'
      have hbyHi := mul_le_mul_of_nonpos_left hyHi hb'
      constructor
      · calc
          lower≤a*xHi+b*yHi+c := h11Lo
          _≤a*x+b*y+c := by linarith
      · calc
          a*x+b*y+c≤a*xLo+b*yLo+c := by linarith
          _≤upper := h00Hi

/-- The four projected interval vertices used by C++ `support` enclose the
projection of every point in their exact rectangle, provided each vertex box
contains its corresponding exact corner. -/
theorem polarCxxSupportVerticesHull4_contains_corner_projections
    (a b : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval)
    (alpha beta x00 y00 x01 y01 x10 y10 x11 y11 : ℝ)
    (ha : polarCxxContains a alpha) (hb : polarCxxContains b beta)
    (hv00x : polarCxxContains v00.1 x00) (hv00y : polarCxxContains v00.2 y00)
    (hv01x : polarCxxContains v01.1 x01) (hv01y : polarCxxContains v01.2 y01)
    (hv10x : polarCxxContains v10.1 x10) (hv10y : polarCxxContains v10.2 y10)
    (hv11x : polarCxxContains v11.1 x11) (hv11y : polarCxxContains v11.2 y11) :
    polarCxxContains (polarCxxSupportVerticesHull4 a b v00 v01 v10 v11)
        (alpha*x00+beta*y00) ∧
      polarCxxContains (polarCxxSupportVerticesHull4 a b v00 v01 v10 v11)
        (alpha*x01+beta*y01) ∧
      polarCxxContains (polarCxxSupportVerticesHull4 a b v00 v01 v10 v11)
        (alpha*x10+beta*y10) ∧
      polarCxxContains (polarCxxSupportVerticesHull4 a b v00 v01 v10 v11)
        (alpha*x11+beta*y11) := by
  let p00 := polarCxxSupportVertexProjection a b v00
  let p01 := polarCxxSupportVertexProjection a b v01
  let p10 := polarCxxSupportVertexProjection a b v10
  let p11 := polarCxxSupportVertexProjection a b v11
  let hleft := polarCxxIntervalHull p00 p01
  let hright := polarCxxIntervalHull p10 p11
  let hull := polarCxxIntervalHull hleft hright
  have hp00 : polarCxxContains p00 (alpha*x00+beta*y00) := by
    dsimp [p00,polarCxxSupportVertexProjection]
    exact polarCxxIntervalAdd_sound (polarCxxIntervalMul a v00.1)
      (polarCxxIntervalMul b v00.2) (alpha*x00) (beta*y00)
      (polarCxxIntervalMul_sound a v00.1 alpha x00 ha hv00x)
      (polarCxxIntervalMul_sound b v00.2 beta y00 hb hv00y)
  have hp01 : polarCxxContains p01 (alpha*x01+beta*y01) := by
    dsimp [p01,polarCxxSupportVertexProjection]
    exact polarCxxIntervalAdd_sound (polarCxxIntervalMul a v01.1)
      (polarCxxIntervalMul b v01.2) (alpha*x01) (beta*y01)
      (polarCxxIntervalMul_sound a v01.1 alpha x01 ha hv01x)
      (polarCxxIntervalMul_sound b v01.2 beta y01 hb hv01y)
  have hp10 : polarCxxContains p10 (alpha*x10+beta*y10) := by
    dsimp [p10,polarCxxSupportVertexProjection]
    exact polarCxxIntervalAdd_sound (polarCxxIntervalMul a v10.1)
      (polarCxxIntervalMul b v10.2) (alpha*x10) (beta*y10)
      (polarCxxIntervalMul_sound a v10.1 alpha x10 ha hv10x)
      (polarCxxIntervalMul_sound b v10.2 beta y10 hb hv10y)
  have hp11 : polarCxxContains p11 (alpha*x11+beta*y11) := by
    dsimp [p11,polarCxxSupportVertexProjection]
    exact polarCxxIntervalAdd_sound (polarCxxIntervalMul a v11.1)
      (polarCxxIntervalMul b v11.2) (alpha*x11) (beta*y11)
      (polarCxxIntervalMul_sound a v11.1 alpha x11 ha hv11x)
      (polarCxxIntervalMul_sound b v11.2 beta y11 hb hv11y)
  have h00 := polarCxxIntervalHull_contains_left p00 p01
    (alpha*x00+beta*y00) hp00
  have h00' := polarCxxIntervalHull_contains_left hleft hright
    (alpha*x00+beta*y00) h00
  have h01 := polarCxxIntervalHull_contains_right p00 p01
    (alpha*x01+beta*y01) hp01
  have h01' := polarCxxIntervalHull_contains_left hleft hright
    (alpha*x01+beta*y01) h01
  have h10 := polarCxxIntervalHull_contains_left p10 p11
    (alpha*x10+beta*y10) hp10
  have h10' := polarCxxIntervalHull_contains_right hleft hright
    (alpha*x10+beta*y10) h10
  have h11 := polarCxxIntervalHull_contains_right p10 p11
    (alpha*x11+beta*y11) hp11
  have h11' := polarCxxIntervalHull_contains_right hleft hright
    (alpha*x11+beta*y11) h11
  exact ⟨h00',h01',h10',h11'⟩

/-- The four projected interval vertices used by C++ `support` enclose the
projection of every point in their exact rectangle, provided each vertex box
contains its corresponding exact corner. -/
theorem polarCxxSupportVerticesHull4_encloses_rectangle_projection
    (a b : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval)
    (alpha beta xLo xHi yLo yHi x y : ℝ)
    (ha : polarCxxContains a alpha) (hb : polarCxxContains b beta)
    (hv00x : polarCxxContains v00.1 xLo) (hv00y : polarCxxContains v00.2 yLo)
    (hv01x : polarCxxContains v01.1 xLo) (hv01y : polarCxxContains v01.2 yHi)
    (hv10x : polarCxxContains v10.1 xHi) (hv10y : polarCxxContains v10.2 yLo)
    (hv11x : polarCxxContains v11.1 xHi) (hv11y : polarCxxContains v11.2 yHi)
    (hxLo : xLo≤x) (hxHi : x≤xHi) (hyLo : yLo≤y) (hyHi : y≤yHi) :
    polarCxxContains (polarCxxSupportVerticesHull4 a b v00 v01 v10 v11)
      (alpha*x+beta*y) := by
  have hcorner := polarCxxSupportVerticesHull4_contains_corner_projections
    a b v00 v01 v10 v11 alpha beta xLo yLo xLo yHi xHi yLo xHi yHi
    ha hb hv00x hv00y hv01x hv01y hv10x hv10y hv11x hv11y
  let hull := polarCxxSupportVerticesHull4 a b v00 v01 v10 v11
  have hrectangle := polarCxxRectangleCornerBounds
    ((hull.lo:ℝ)/1000000) ((hull.hi:ℝ)/1000000)
    alpha beta 0 xLo xHi yLo yHi x y hxLo hxHi hyLo hyHi
    (by simpa [hull,polarCxxContains] using hcorner.1.1)
    (by simpa [hull,polarCxxContains] using hcorner.1.2)
    (by simpa [hull,polarCxxContains] using hcorner.2.1.1)
    (by simpa [hull,polarCxxContains] using hcorner.2.1.2)
    (by simpa [hull,polarCxxContains] using hcorner.2.2.1.1)
    (by simpa [hull,polarCxxContains] using hcorner.2.2.1.2)
    (by simpa [hull,polarCxxContains] using hcorner.2.2.2.1)
    (by simpa [hull,polarCxxContains] using hcorner.2.2.2.2)
  simpa [polarCxxContains] using hrectangle

/-- Convert affine wall-contact equations into a strip constraint. If the
world projection of the support rectangle lies between the four corner
values, the corresponding placement linear form differs by at most the
transverse-square support radius. -/
theorem polarCxxAffineContactProjectionBound
    (lower upper alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
      τx τy τc ζx ζy ζc v0 v1 xLo xHi yLo yHi x y : ℝ)
    (hv0 : -1/2≤v0 ∧ v0≤1/2) (hv1 : -1/2≤v1 ∧ v1≤1/2)
    (hxLo : xLo≤x) (hxHi : x≤xHi) (hyLo : yLo≤y) (hyHi : y≤yHi)
    (hτ : tau+gτ0*v0+gτ1*v1=τx*x+τy*y+τc)
    (hζ : zeta+gζ0*v0+gζ1*v1=ζx*x+ζy*y+ζc)
    (h00Lo : lower≤(alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc)
    (h00Hi : (alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤upper)
    (h01Lo : lower≤(alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc)
    (h01Hi : (alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤upper)
    (h10Lo : lower≤(alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc)
    (h10Hi : (alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤upper)
    (h11Lo : lower≤(alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc)
    (h11Hi : (alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤upper) :
    lower-(|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 ≤
      alpha*tau+beta*zeta ∧
    alpha*tau+beta*zeta ≤
      upper+(|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 := by
  let cx := alpha*τx+beta*ζx
  let cy := alpha*τy+beta*ζy
  let cc := alpha*τc+beta*ζc
  let e0 := alpha*gτ0+beta*gζ0
  let e1 := alpha*gτ1+beta*gζ1
  let radius := (|e0|+|e1|)/2
  have hCorners := polarCxxRectangleCornerBounds lower upper cx cy cc
    xLo xHi yLo yHi x y hxLo hxHi hyLo hyHi
    (by dsimp [cx,cy,cc]; linarith [h00Lo])
    (by dsimp [cx,cy,cc]; linarith [h00Hi])
    (by dsimp [cx,cy,cc]; linarith [h01Lo])
    (by dsimp [cx,cy,cc]; linarith [h01Hi])
    (by dsimp [cx,cy,cc]; linarith [h10Lo])
    (by dsimp [cx,cy,cc]; linarith [h10Hi])
    (by dsimp [cx,cy,cc]; linarith [h11Lo])
    (by dsimp [cx,cy,cc]; linarith [h11Hi])
  have hτscaled := congrArg (fun t : ℝ => alpha*t) hτ
  have hζscaled := congrArg (fun t : ℝ => beta*t) hζ
  have hTransform :
      alpha*tau+beta*zeta=cx*x+cy*y+cc-(e0*v0+e1*v1) := by
    dsimp [cx,cy,cc,e0,e1]
    nlinarith [hτscaled,hζscaled]
  have hOffset := polarCxxAffineSquareOffset_bound e0 e1 v0 v1 hv0 hv1
  have hOffsetLower :
      -(|alpha*gτ0+beta*gζ0|+|alpha*gτ1+beta*gζ1|)/2≤-(e0*v0+e1*v1) := by
    dsimp [e0,e1]
    have hsum : e0*v0+e1*v1≤(|e0|+|e1|)/2 := (le_abs_self _).trans hOffset
    linarith
  have hOffsetUpper : -(e0*v0+e1*v1)≤
      (|alpha*gτ0+beta*gζ0|+|alpha*gτ1+beta*gζ1|)/2 := by
    dsimp [e0,e1]
    have hneg : -(e0*v0+e1*v1)≤|e0*v0+e1*v1| := neg_le_abs _
    linarith
  constructor
  · rw [hTransform]
    have hWorld := hCorners.1
    dsimp [cx,cy,cc] at hWorld
    dsimp [cx,cy,cc,e0,e1]
    linarith [hWorld,hOffsetLower]
  · rw [hTransform]
    have hWorld := hCorners.2
    dsimp [cx,cy,cc] at hWorld
    dsimp [cx,cy,cc,e0,e1]
    linarith [hWorld,hOffsetUpper]

/-- The actual interval hull of four projected support vertices yields a
strip bound once those boxes contain the four affine contact corners. -/
theorem polarCxxAffineContactStripBoundFromIntervalCorners
    (aI bI : PolarCxxInterval)
    (v00 v01 v10 v11 : PolarCxxInterval × PolarCxxInterval)
    (alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
      τx τy τc ζx ζy ζc v0 v1 xLo xHi yLo yHi x y : ℝ)
    (ha : polarCxxContains aI alpha) (hb : polarCxxContains bI beta)
    (hv00x : polarCxxContains v00.1 (τx*xLo+τy*yLo+τc))
    (hv00y : polarCxxContains v00.2 (ζx*xLo+ζy*yLo+ζc))
    (hv01x : polarCxxContains v01.1 (τx*xLo+τy*yHi+τc))
    (hv01y : polarCxxContains v01.2 (ζx*xLo+ζy*yHi+ζc))
    (hv10x : polarCxxContains v10.1 (τx*xHi+τy*yLo+τc))
    (hv10y : polarCxxContains v10.2 (ζx*xHi+ζy*yLo+ζc))
    (hv11x : polarCxxContains v11.1 (τx*xHi+τy*yHi+τc))
    (hv11y : polarCxxContains v11.2 (ζx*xHi+ζy*yHi+ζc))
    (hv0 : -1/2≤v0 ∧ v0≤1/2) (hv1 : -1/2≤v1 ∧ v1≤1/2)
    (hxLo : xLo≤x) (hxHi : x≤xHi) (hyLo : yLo≤y) (hyHi : y≤yHi)
    (hτ : tau+gτ0*v0+gτ1*v1=τx*x+τy*y+τc)
    (hζ : zeta+gζ0*v0+gζ1*v1=ζx*x+ζy*y+ζc) :
    ((polarCxxSupportVerticesHull4 aI bI v00 v01 v10 v11).lo:ℝ)/1000000-
        (|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 ≤
      alpha*tau+beta*zeta ∧
    alpha*tau+beta*zeta ≤
      ((polarCxxSupportVerticesHull4 aI bI v00 v01 v10 v11).hi:ℝ)/1000000+
        (|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 := by
  let X00 := τx*xLo+τy*yLo+τc
  let Z00 := ζx*xLo+ζy*yLo+ζc
  let X01 := τx*xLo+τy*yHi+τc
  let Z01 := ζx*xLo+ζy*yHi+ζc
  let X10 := τx*xHi+τy*yLo+τc
  let Z10 := ζx*xHi+ζy*yLo+ζc
  let X11 := τx*xHi+τy*yHi+τc
  let Z11 := ζx*xHi+ζy*yHi+ζc
  let hull := polarCxxSupportVerticesHull4 aI bI v00 v01 v10 v11
  have hcorners := polarCxxSupportVerticesHull4_contains_corner_projections
    aI bI v00 v01 v10 v11 alpha beta X00 Z00 X01 Z01 X10 Z10 X11 Z11
    ha hb hv00x hv00y hv01x hv01y hv10x hv10y hv11x hv11y
  have h00Lo : (hull.lo:ℝ)/1000000≤
      (alpha*τx+beta*ζx)*xLo+(alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc := by
    calc
      _ ≤ alpha*X00+beta*Z00 := by simpa [hull,polarCxxContains] using hcorners.1.1
      _ = _ := by dsimp [X00,Z00]; ring
  have h00Hi :
      (alpha*τx+beta*ζx)*xLo+(alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤
        (hull.hi:ℝ)/1000000 := by
    calc
      _ = alpha*X00+beta*Z00 := by dsimp [X00,Z00]; ring
      _ ≤ _ := by simpa [hull,polarCxxContains] using hcorners.1.2
  have h01Lo : (hull.lo:ℝ)/1000000≤
      (alpha*τx+beta*ζx)*xLo+(alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc := by
    calc
      _ ≤ alpha*X01+beta*Z01 := by simpa [hull,polarCxxContains] using hcorners.2.1.1
      _ = _ := by dsimp [X01,Z01]; ring
  have h01Hi :
      (alpha*τx+beta*ζx)*xLo+(alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤
        (hull.hi:ℝ)/1000000 := by
    calc
      _ = alpha*X01+beta*Z01 := by dsimp [X01,Z01]; ring
      _ ≤ _ := by simpa [hull,polarCxxContains] using hcorners.2.1.2
  have h10Lo : (hull.lo:ℝ)/1000000≤
      (alpha*τx+beta*ζx)*xHi+(alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc := by
    calc
      _ ≤ alpha*X10+beta*Z10 := by simpa [hull,polarCxxContains] using hcorners.2.2.1.1
      _ = _ := by dsimp [X10,Z10]; ring
  have h10Hi :
      (alpha*τx+beta*ζx)*xHi+(alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤
        (hull.hi:ℝ)/1000000 := by
    calc
      _ = alpha*X10+beta*Z10 := by dsimp [X10,Z10]; ring
      _ ≤ _ := by simpa [hull,polarCxxContains] using hcorners.2.2.1.2
  have h11Lo : (hull.lo:ℝ)/1000000≤
      (alpha*τx+beta*ζx)*xHi+(alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc := by
    calc
      _ ≤ alpha*X11+beta*Z11 := by simpa [hull,polarCxxContains] using hcorners.2.2.2.1
      _ = _ := by dsimp [X11,Z11]; ring
  have h11Hi :
      (alpha*τx+beta*ζx)*xHi+(alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤
        (hull.hi:ℝ)/1000000 := by
    calc
      _ = alpha*X11+beta*Z11 := by dsimp [X11,Z11]; ring
      _ ≤ _ := by simpa [hull,polarCxxContains] using hcorners.2.2.2.2
  exact polarCxxAffineContactProjectionBound
    ((hull.lo:ℝ)/1000000) ((hull.hi:ℝ)/1000000)
    alpha beta tau zeta gτ0 gτ1 gζ0 gζ1 τx τy τc ζx ζy ζc
    v0 v1 xLo xHi yLo yHi x y hv0 hv1 hxLo hxHi hyLo hyHi hτ hζ
    h00Lo h00Hi h01Lo h01Hi h10Lo h10Hi h11Lo h11Hi

/-- A convenient specialization whose interval endpoints are the minimum
and maximum of the four exact affine corner projections. -/
theorem polarCxxAffineContactRectangleRange
    (alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
      τx τy τc ζx ζy ζc v0 v1 xLo xHi yLo yHi x y : ℝ)
    (hv0 : -1/2≤v0 ∧ v0≤1/2) (hv1 : -1/2≤v1 ∧ v1≤1/2)
    (hxLo : xLo≤x) (hxHi : x≤xHi) (hyLo : yLo≤y) (hyHi : y≤yHi)
    (hτ : tau+gτ0*v0+gτ1*v1=τx*x+τy*y+τc)
    (hζ : zeta+gζ0*v0+gζ1*v1=ζx*x+ζy*y+ζc) :
    let f00 := alpha*(τx*xLo+τy*yLo+τc)+beta*(ζx*xLo+ζy*yLo+ζc)
    let f01 := alpha*(τx*xLo+τy*yHi+τc)+beta*(ζx*xLo+ζy*yHi+ζc)
    let f10 := alpha*(τx*xHi+τy*yLo+τc)+beta*(ζx*xHi+ζy*yLo+ζc)
    let f11 := alpha*(τx*xHi+τy*yHi+τc)+beta*(ζx*xHi+ζy*yHi+ζc)
    min (min f00 f01) (min f10 f11)-
        (|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 ≤
      alpha*tau+beta*zeta ∧
    alpha*tau+beta*zeta ≤
      max (max f00 f01) (max f10 f11)+
        (|(alpha*gτ0+beta*gζ0)|+|(alpha*gτ1+beta*gζ1)|)/2 := by
  let f00 := alpha*(τx*xLo+τy*yLo+τc)+beta*(ζx*xLo+ζy*yLo+ζc)
  let f01 := alpha*(τx*xLo+τy*yHi+τc)+beta*(ζx*xLo+ζy*yHi+ζc)
  let f10 := alpha*(τx*xHi+τy*yLo+τc)+beta*(ζx*xHi+ζy*yLo+ζc)
  let f11 := alpha*(τx*xHi+τy*yHi+τc)+beta*(ζx*xHi+ζy*yHi+ζc)
  let lower := min (min f00 f01) (min f10 f11)
  let upper := max (max f00 f01) (max f10 f11)
  let cx := alpha*τx+beta*ζx
  let cy := alpha*τy+beta*ζy
  let cc := alpha*τc+beta*ζc
  have h00Lo : lower≤f00 := by
    have h : lower≤f00 := by
      dsimp [lower]
      exact (min_le_left _ _).trans (min_le_left _ _)
    exact h
  have h00Hi : f00≤upper := by
    have h : f00≤upper := by
      dsimp [upper]
      exact (le_max_left f00 f01).trans
        (le_max_left (max f00 f01) (max f10 f11))
    exact h
  have h01Lo : lower≤f01 := by
    have h : lower≤f01 := by
      dsimp [lower]
      exact (min_le_left _ _).trans (min_le_right _ _)
    exact h
  have h01Hi : f01≤upper := by
    have h : f01≤upper := by
      dsimp [upper]
      exact (le_max_right f00 f01).trans
        (le_max_left (max f00 f01) (max f10 f11))
    exact h
  have h10Lo : lower≤f10 := by
    have h : lower≤f10 := by
      dsimp [lower]
      exact (min_le_right _ _).trans (min_le_left _ _)
    exact h
  have h10Hi : f10≤upper := by
    have h : f10≤upper := by
      dsimp [upper]
      exact (le_max_left f10 f11).trans
        (le_max_right (max f00 f01) (max f10 f11))
    exact h
  have h11Lo : lower≤f11 := by
    have h : lower≤f11 := by
      dsimp [lower]
      exact (min_le_right _ _).trans (min_le_right _ _)
    exact h
  have h11Hi : f11≤upper := by
    have h : f11≤upper := by
      dsimp [upper]
      exact (le_max_right f10 f11).trans
        (le_max_right (max f00 f01) (max f10 f11))
    exact h
  have h00Lo' : lower≤cx*xLo+cy*yLo+cc := by
    calc lower≤f00 := h00Lo
      _ = cx*xLo+cy*yLo+cc := by dsimp [f00,cx,cy,cc]; ring
  have h00Hi' : cx*xLo+cy*yLo+cc≤upper := by
    calc cx*xLo+cy*yLo+cc = f00 := by dsimp [f00,cx,cy,cc]; ring
      _≤upper := h00Hi
  have h01Lo' : lower≤cx*xLo+cy*yHi+cc := by
    calc lower≤f01 := h01Lo
      _ = cx*xLo+cy*yHi+cc := by dsimp [f01,cx,cy,cc]; ring
  have h01Hi' : cx*xLo+cy*yHi+cc≤upper := by
    calc cx*xLo+cy*yHi+cc = f01 := by dsimp [f01,cx,cy,cc]; ring
      _≤upper := h01Hi
  have h10Lo' : lower≤cx*xHi+cy*yLo+cc := by
    calc lower≤f10 := h10Lo
      _ = cx*xHi+cy*yLo+cc := by dsimp [f10,cx,cy,cc]; ring
  have h10Hi' : cx*xHi+cy*yLo+cc≤upper := by
    calc cx*xHi+cy*yLo+cc = f10 := by dsimp [f10,cx,cy,cc]; ring
      _≤upper := h10Hi
  have h11Lo' : lower≤cx*xHi+cy*yHi+cc := by
    calc lower≤f11 := h11Lo
      _ = cx*xHi+cy*yHi+cc := by dsimp [f11,cx,cy,cc]; ring
  have h11Hi' : cx*xHi+cy*yHi+cc≤upper := by
    calc cx*xHi+cy*yHi+cc = f11 := by dsimp [f11,cx,cy,cc]; ring
      _≤upper := h11Hi
  have h00LoExpanded : lower≤(alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc := by
    calc lower≤cx*xLo+cy*yLo+cc := h00Lo'
      _ = _ := by dsimp [cx,cy,cc]; ring
  have h00HiExpanded : (alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤upper := by
    calc _ = cx*xLo+cy*yLo+cc := by dsimp [cx,cy,cc]; ring
      _≤upper := h00Hi'
  have h01LoExpanded : lower≤(alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc := by
    calc lower≤cx*xLo+cy*yHi+cc := h01Lo'
      _ = _ := by dsimp [cx,cy,cc]; ring
  have h01HiExpanded : (alpha*τx+beta*ζx)*xLo+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤upper := by
    calc _ = cx*xLo+cy*yHi+cc := by dsimp [cx,cy,cc]; ring
      _≤upper := h01Hi'
  have h10LoExpanded : lower≤(alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc := by
    calc lower≤cx*xHi+cy*yLo+cc := h10Lo'
      _ = _ := by dsimp [cx,cy,cc]; ring
  have h10HiExpanded : (alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yLo+alpha*τc+beta*ζc≤upper := by
    calc _ = cx*xHi+cy*yLo+cc := by dsimp [cx,cy,cc]; ring
      _≤upper := h10Hi'
  have h11LoExpanded : lower≤(alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc := by
    calc lower≤cx*xHi+cy*yHi+cc := h11Lo'
      _ = _ := by dsimp [cx,cy,cc]; ring
  have h11HiExpanded : (alpha*τx+beta*ζx)*xHi+
      (alpha*τy+beta*ζy)*yHi+alpha*τc+beta*ζc≤upper := by
    calc _ = cx*xHi+cy*yHi+cc := by dsimp [cx,cy,cc]; ring
      _≤upper := h11Hi'
  have hContact := polarCxxAffineContactProjectionBound lower upper alpha beta
    tau zeta gτ0 gτ1 gζ0 gζ1 τx τy τc ζx ζy ζc v0 v1
    xLo xHi yLo yHi x y hv0 hv1 hxLo hxHi hyLo hyHi hτ hζ
      h00LoExpanded h00HiExpanded h01LoExpanded h01HiExpanded
      h10LoExpanded h10HiExpanded h11LoExpanded h11HiExpanded
  simpa [lower,upper] using hContact

/-- The placement coordinates used by the interval cover follow from one
rigid affine pose. The lower x-wall point, upper z-wall point, and z=0
support point need not share a longitudinal coordinate. -/
theorem polarCxxRigidPose_wall_contact_equations
    (row0 row1 : PolarCxxRealRow)
    (crossing0 crossing1 level0 level1 u k p ox oy oz tau zeta
      sa sb sc va0 va1 vb0 vb1 vc0 vc1 ya za yb yc xb xc : ℝ)
    (hu : 0<u) (hk : 0<k)
    (hcross0 : crossing0=row0.y-(k/u)*row0.x)
    (hcross1 : crossing1=row1.y-(k/u)*row1.x)
    (hlevel0 : level0=row0.z-(p/k)*row0.y)
    (hlevel1 : level1=row1.z-(p/k)*row1.y)
    (htau : tau=oy-(k/u)*ox-1)
    (hzeta : zeta=oz-(p/k)*(oy-3))
    (hax : (0:ℝ)=ox+u*sa+row0.x*va0+row1.x*va1)
    (hay : ya=oy+k*sa+row0.y*va0+row1.y*va1)
    (haz : za=oz+p*sa+row0.z*va0+row1.z*va1)
    (hbx : xb=ox+u*sb+row0.x*vb0+row1.x*vb1)
    (hby : yb=oy+k*sb+row0.y*vb0+row1.y*vb1)
    (hbz : (1:ℝ)=oz+p*sb+row0.z*vb0+row1.z*vb1)
    (hcx : xc=ox+u*sc+row0.x*vc0+row1.x*vc1)
    (hcy : yc=oy+k*sc+row0.y*vc0+row1.y*vc1)
    (hcz : (0:ℝ)=oz+p*sc+row0.z*vc0+row1.z*vc1) :
    tau+crossing0*va0+crossing1*va1=ya-1 ∧
    tau+crossing0*vb0+crossing1*vb1=yb-1-(k/u)*xb ∧
    tau+crossing0*vc0+crossing1*vc1=yc-1-(k/u)*xc ∧
    zeta+level0*va0+level1*va1=za-(p/k)*(ya-3) ∧
    zeta+level0*vb0+level1*vb1=1-(p/k)*(yb-3) ∧
    zeta+level0*vc0+level1*vc1=-(p/k)*(yc-3) := by
  have hu0 : u≠0 := ne_of_gt hu
  have hk0 : k≠0 := ne_of_gt hk
  have haProjection :
      ya-(k/u)*(0:ℝ)=oy-(k/u)*ox+
        (row0.y-(k/u)*row0.x)*va0+(row1.y-(k/u)*row1.x)*va1 := by
    rw [hax,hay]
    field_simp [hu0]
    ring
  have hbProjection :
      yb-(k/u)*xb=oy-(k/u)*ox+
        (row0.y-(k/u)*row0.x)*vb0+(row1.y-(k/u)*row1.x)*vb1 := by
    rw [hbx,hby]
    field_simp [hu0]
    ring
  have hcProjection :
      yc-(k/u)*xc=oy-(k/u)*ox+
        (row0.y-(k/u)*row0.x)*vc0+(row1.y-(k/u)*row1.x)*vc1 := by
    rw [hcx,hcy]
    field_simp [hu0]
    ring
  have haHeightProjection :
      za-(p/k)*ya=oz-(p/k)*oy+
        (row0.z-(p/k)*row0.y)*va0+(row1.z-(p/k)*row1.y)*va1 := by
    rw [haz,hay]
    field_simp [hk0]
    ring
  have hbHeightProjection :
      (1:ℝ)-(p/k)*yb=oz-(p/k)*oy+
        (row0.z-(p/k)*row0.y)*vb0+(row1.z-(p/k)*row1.y)*vb1 := by
    rw [hbz,hby]
    field_simp [hk0]
    ring
  have hcHeightProjection :
      (0:ℝ)-(p/k)*yc=oz-(p/k)*oy+
        (row0.z-(p/k)*row0.y)*vc0+(row1.z-(p/k)*row1.y)*vc1 := by
    rw [hcz,hcy]
    field_simp [hk0]
    ring
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hcross0,hcross1,htau]
    linarith [haProjection]
  · rw [hcross0,hcross1,htau]
    linarith [hbProjection]
  · rw [hcross0,hcross1,htau]
    linarith [hcProjection]
  · rw [hlevel0,hlevel1,hzeta]
    linarith [haHeightProjection]
  · rw [hlevel0,hlevel1,hzeta]
    linarith [hbHeightProjection]
  · rw [hlevel0,hlevel1,hzeta]
    linarith [hcHeightProjection]

/-- Combine the two ordered wall contacts into the exact support interval
used by `support_bounds`: the lower endpoint comes from the upper-wall point,
and the upper endpoint comes from the lower-wall point. -/
theorem polarCxxWallSupport_linear_range
    (gτ0 gτ1 gζ0 gζ1 a q w τ ζ
      va0 va1 vb0 vb1 ya za yb xb : ℝ)
    (ha : 0≤a) (hw : 0≤w)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hza : 0≤za ∧ za≤1)
    (hyb : 5≤yb ∧ yb≤6) (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+gτ0*va0+gτ1*va1=ya-1)
    (hζa : ζ+gζ0*va0+gζ1*va1=za-q*(ya-3))
    (hτb : τ+gτ0*vb0+gτ1*vb1=yb-1-a*xb)
    (hζb : ζ+gζ0*vb0+gζ1*vb1=1-q*(yb-3)) :
    4-a+w-2*w*q+min (0:ℝ) (1-w*q)-
        (|(gτ0+w*gζ0)|+|(gτ1+w*gζ1)|)/2 ≤ τ+w*ζ ∧
      τ+w*ζ ≤ w+2*w*q+max (0:ℝ) (w*q-1)+
        (|(gτ0+w*gζ0)|+|(gτ1+w*gζ1)|)/2 := by
  let d : ℝ := w*q
  let c0 : ℝ := gτ0+w*gζ0
  let c1 : ℝ := gτ1+w*gζ1
  let radius : ℝ := (|c0|+|c1|)/2
  have hA := polarCxxAffineSquareOffset_bound c0 c1 va0 va1 hva0 hva1
  have hB := polarCxxAffineSquareOffset_bound c0 c1 vb0 vb1 hvb0 hvb1
  have hAlo : -(c0*va0+c1*va1)≤radius := by
    dsimp [radius]
    have habs := hA
    have hneg : -(c0*va0+c1*va1)≤|c0*va0+c1*va1| := neg_le_abs _
    linarith
  have hBhi : -(c0*vb0+c1*vb1)≥-radius := by
    dsimp [radius]
    have hsum : c0*vb0+c1*vb1≤(|c0|+|c1|)/2 :=
      (le_abs_self _).trans hB
    linarith
  have hscaledA := congrArg (fun x : ℝ => w*x) hζa
  have hscaledB := congrArg (fun x : ℝ => w*x) hζb
  have hAcombined :
      τ+w*ζ=(1-d)*ya-1+w*za+3*d-(c0*va0+c1*va1) := by
    dsimp [d,c0,c1]
    nlinarith [hτa,hscaledA]
  have hBcombined :
      τ+w*ζ=(1-d)*yb-1-a*xb+w+3*d-(c0*vb0+c1*vb1) := by
    dsimp [d,c0,c1]
    nlinarith [hτb,hscaledB]
  have hUpperY : (1-d)*ya≤max (0:ℝ) (1-d) := by
    by_cases hd : 0≤1-d
    · rw [max_eq_right hd]
      calc
        (1-d)*ya ≤ (1-d)*1 := mul_le_mul_of_nonneg_left hya.2 hd
        _ = 1-d := by ring
    · have hd' : 1-d≤0 := le_of_not_ge hd
      rw [max_eq_left hd']
      exact mul_nonpos_of_nonpos_of_nonneg hd' hya.1
  have hUpperZ : w*za≤w := by
    calc
      w*za ≤ w*1 := mul_le_mul_of_nonneg_left hza.2 hw
      _ = w := by ring
  have hMaxId :
      max (0:ℝ) (1-d)-1+3*d=2*d+max (0:ℝ) (d-1) := by
    by_cases hd : d≤1
    · have h1 : 0≤1-d := sub_nonneg.mpr hd
      have h2 : d-1≤0 := sub_nonpos.mpr hd
      rw [max_eq_right h1, max_eq_left h2]
      ring
    · have hd' : 1≤d := le_of_not_ge hd
      have h1 : 1-d≤0 := sub_nonpos.mpr hd'
      have h2 : 0≤d-1 := sub_nonneg.mpr hd'
      rw [max_eq_left h1, max_eq_right h2]
      ring
  have hRiseLower : min (0:ℝ) (1-d)≤(1-d)*(yb-5) := by
    by_cases hd : 0≤1-d
    · rw [min_eq_left hd]
      exact mul_nonneg hd (by linarith [hyb.1])
    · have hd' : 1-d≤0 := le_of_not_ge hd
      rw [min_eq_right hd']
      have htop : yb-5≤1 := by linarith [hyb.2]
      calc
        1-d=(1-d)*1 := by ring
        _ ≤ (1-d)*(yb-5) := mul_le_mul_of_nonpos_left htop hd'
  have hAx : -a*xb≥-a := by
    have hmul := mul_le_mul_of_nonneg_left hxb.2 ha
    linarith
  constructor
  · have hLow := hBcombined
    have hBase :
        (1-d)*yb-1-a*xb+w+3*d =
          4-a+w-2*d+(1-d)*(yb-5)+(-a*xb+a) := by ring
    rw [hBase] at hLow
    have hLowBound :
        4-a+w-2*d+min (0:ℝ) (1-d)-radius ≤
          (1-d)*yb-1-a*xb+w+3*d-(c0*vb0+c1*vb1) := by
      rw [hBase]
      linarith [hRiseLower,hAx,hBhi]
    convert hLowBound.trans_eq hBcombined.symm using 1
    dsimp [d,radius,c0,c1]
    ring
  · have hHigh := hAcombined
    have hBase :
        (1-d)*ya-1+w*za+3*d ≤ max (0:ℝ) (1-d)-1+w+3*d := by
      linarith [hUpperY,hUpperZ]
    have hTarget :
        max (0:ℝ) (1-d)-1+w+3*d =
          w+2*d+max (0:ℝ) (d-1) := by
      linarith [hMaxId]
    rw [hTarget] at hBase
    have hHighBound :
        (1-d)*ya-1+w*za+3*d-(c0*va0+c1*va1) ≤
          w+2*d+max (0:ℝ) (d-1)+radius := by
      linarith [hAlo,hBase]
    convert hAcombined.trans_le hHighBound using 1
    dsimp [d,radius,c0,c1]
    ring

/-- The integer endpoints returned by `polarCxxSupportBounds` outwardly
enclose the exact support interval proved above. -/
theorem polarCxxSupportBounds_encloses_wall_support
    (frame : PolarCxxLowPolarPlacementFrame) (twiceWeight : ℤ)
    (u k p τ ζ gτ0 gτ1 gζ0 gζ1 va0 va1 vb0 vb1 ya za yb xb : ℝ)
    (hweight : 0<twiceWeight)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 gτ0)
    (hcross1 : polarCxxContains frame.crossing1 gτ1)
    (hlevel0 : polarCxxContains frame.level0 gζ0)
    (hlevel1 : polarCxxContains frame.level1 gζ1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hza : 0≤za ∧ za≤1)
    (hyb : 5≤yb ∧ yb≤6) (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+gτ0*va0+gτ1*va1=ya-1)
    (hζa : ζ+gζ0*va0+gζ1*va1=za-(p/k)*(ya-3))
    (hτb : τ+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : ζ+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3)) :
    polarCxxPlacementSupportPointwise τ ζ
      (polarCxxSupportBounds frame twiceWeight) := by
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let two : PolarCxxInterval := ⟨2000000,2000000⟩
  let four : PolarCxxInterval := ⟨4000000,4000000⟩
  let weightI : PolarCxxInterval := ⟨twiceWeight*500000,twiceWeight*500000⟩
  let weight : ℝ := (twiceWeight:ℝ)/2
  let ratioU := polarCxxIntervalDiv frame.vertical frame.advance
  let ratioP := polarCxxIntervalDiv frame.pitch frame.vertical
  let drift := polarCxxIntervalMul weightI ratioP
  let combined0 := polarCxxIntervalAdd frame.crossing0
    (polarCxxIntervalMul weightI frame.level0)
  let combined1 := polarCxxIntervalAdd frame.crossing1
    (polarCxxIntervalMul weightI frame.level1)
  let twicePitch := polarCxxIntervalMul two frame.pitch
  let twicePitchRatio := polarCxxIntervalDiv twicePitch frame.vertical
  let minimum := polarCxxIntervalAdd
    (polarCxxIntervalSub four ratioU)
    (polarCxxIntervalMul weightI (polarCxxIntervalSub one twicePitchRatio))
  let rising := polarCxxIntervalSub one drift
  let upperBase := polarCxxIntervalAdd weightI (polarCxxIntervalMul two drift)
  let excursion := polarCxxRadius combined0 combined1
  let output := polarCxxSupportBounds frame twiceWeight
  have hweightEq : ((twiceWeight*500000:ℤ):ℝ)/1000000=weight := by
    dsimp [weight]
    push_cast
    ring
  have hweightI : polarCxxContains weightI weight := by
    rw [polarCxxContains]
    constructor
    · change ((twiceWeight*500000:ℤ):ℝ)/1000000≤weight
      rw [hweightEq]
    · change weight≤((twiceWeight*500000:ℤ):ℝ)/1000000
      rw [hweightEq]
  have hone : polarCxxContains one 1 := by norm_num [polarCxxContains,one]
  have htwo : polarCxxContains two 2 := by norm_num [polarCxxContains,two]
  have hfour : polarCxxContains four 4 := by norm_num [polarCxxContains,four]
  have hratioU : polarCxxContains ratioU (k/u) :=
    polarCxxIntervalDiv_sound frame.vertical frame.advance k u hvertical hadvance hadvancePos
  have hratioP : polarCxxContains ratioP (p/k) :=
    polarCxxIntervalDiv_sound frame.pitch frame.vertical p k hpitch hvertical hverticalPos
  have hdrift : polarCxxContains drift (weight*(p/k)) :=
    polarCxxIntervalMul_sound weightI ratioP weight (p/k) hweightI hratioP
  have htwicePitch : polarCxxContains twicePitch (2*p) :=
    polarCxxIntervalMul_sound two frame.pitch 2 p htwo hpitch
  have htwicePitchRatio : polarCxxContains twicePitchRatio (2*p/k) :=
    polarCxxIntervalDiv_sound twicePitch frame.vertical (2*p) k
      htwicePitch hvertical hverticalPos
  have hshape : polarCxxContains (polarCxxIntervalSub one twicePitchRatio)
      (1-2*p/k) := polarCxxIntervalSub_sound one twicePitchRatio 1 (2*p/k) hone htwicePitchRatio
  have hweightedShape : polarCxxContains
      (polarCxxIntervalMul weightI (polarCxxIntervalSub one twicePitchRatio))
      (weight*(1-2*p/k)) := polarCxxIntervalMul_sound weightI
        (polarCxxIntervalSub one twicePitchRatio) weight (1-2*p/k) hweightI hshape
  have hfourMinusRatio : polarCxxContains (polarCxxIntervalSub four ratioU)
      (4-k/u) := polarCxxIntervalSub_sound four ratioU 4 (k/u) hfour hratioU
  have hminimum : polarCxxContains minimum
      (4-k/u+weight*(1-2*p/k)) := by
    dsimp [minimum]
    exact polarCxxIntervalAdd_sound (polarCxxIntervalSub four ratioU)
      (polarCxxIntervalMul weightI (polarCxxIntervalSub one twicePitchRatio))
      (4-k/u) (weight*(1-2*p/k)) hfourMinusRatio hweightedShape
  have htwiceDrift : polarCxxContains (polarCxxIntervalMul two drift)
      (2*(weight*(p/k))) := polarCxxIntervalMul_sound two drift 2
        (weight*(p/k)) htwo hdrift
  have hupperBase : polarCxxContains upperBase
      (weight+2*(weight*(p/k))) := by
    dsimp [upperBase]
    exact polarCxxIntervalAdd_sound weightI (polarCxxIntervalMul two drift)
      weight (2*(weight*(p/k))) hweightI htwiceDrift
  have hrising : polarCxxContains rising (1-weight*(p/k)) := by
    dsimp [rising]
    exact polarCxxIntervalSub_sound one drift 1 (weight*(p/k)) hone hdrift
  have hcombined0 : polarCxxContains combined0 (gτ0+weight*gζ0) := by
    dsimp [combined0]
    exact polarCxxIntervalAdd_sound frame.crossing0
      (polarCxxIntervalMul weightI frame.level0) gτ0 (weight*gζ0) hcross0
      (polarCxxIntervalMul_sound weightI frame.level0 weight gζ0 hweightI hlevel0)
  have hcombined1 : polarCxxContains combined1 (gτ1+weight*gζ1) := by
    dsimp [combined1]
    exact polarCxxIntervalAdd_sound frame.crossing1
      (polarCxxIntervalMul weightI frame.level1) gτ1 (weight*gζ1) hcross1
      (polarCxxIntervalMul_sound weightI frame.level1 weight gζ1 hweightI hlevel1)
  have hradius := polarCxxRadius_ge_half_abs_sum combined0 combined1
    (gτ0+weight*gζ0) (gτ1+weight*gζ1) hcombined0 hcombined1
  have huPos : 0<u := by
    have hscaled : 0<(frame.advance.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hadvancePos) (by norm_num)
    exact lt_of_lt_of_le hscaled hadvance.1
  have hkPos : 0<k := by
    have hscaled : 0<(frame.vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    exact lt_of_lt_of_le hscaled hvertical.1
  have haPos : 0<k/u := div_pos hkPos huPos
  have hwNonneg : 0≤weight := by
    dsimp [weight]
    exact div_nonneg (by exact_mod_cast hweight.le) (by norm_num)
  have hreal := polarCxxWallSupport_linear_range
    gτ0 gτ1 gζ0 gζ1 (k/u) (p/k) weight τ ζ
    va0 va1 vb0 vb1 ya za yb xb (le_of_lt haPos) hwNonneg
    hva0 hva1 hvb0 hvb1 hya hza hyb hxb hτa hζa hτb hζb
  have hLoCast :
      ((minimum.lo+min 0 rising.lo-excursion:ℤ):ℝ)=
        (minimum.lo:ℝ)+min (0:ℝ) (rising.lo:ℝ)-(excursion:ℝ) := by
    push_cast
    ring
  have hLoFormula :
      ((output.lo:ℤ):ℝ)/1000000=
        (minimum.lo:ℝ)/1000000+
          min (0:ℝ) ((rising.lo:ℝ)/1000000)-(excursion:ℝ)/1000000 := by
    change ((minimum.lo+min 0 rising.lo-excursion:ℤ):ℝ)/1000000 = _
    rw [hLoCast]
    calc
      _ = (minimum.lo:ℝ)/1000000+
          min (0:ℝ) (rising.lo:ℝ)/1000000-(excursion:ℝ)/1000000 := by ring
      _ = (minimum.lo:ℝ)/1000000+
          min (0:ℝ) ((rising.lo:ℝ)/1000000)-(excursion:ℝ)/1000000 := by
        rw [real_min_zero_scaled]
  have hHiCast :
      ((upperBase.hi+max 0 (-rising.lo)+excursion:ℤ):ℝ)=
        (upperBase.hi:ℝ)+max (0:ℝ) (-(rising.lo:ℝ))+(excursion:ℝ) := by
    push_cast
    ring
  have hHiFormula :
      ((output.hi:ℤ):ℝ)/1000000=
        (upperBase.hi:ℝ)/1000000+
          max (0:ℝ) (-(rising.lo:ℝ)/1000000)+(excursion:ℝ)/1000000 := by
    change ((upperBase.hi+max 0 (-rising.lo)+excursion:ℤ):ℝ)/1000000 = _
    rw [hHiCast]
    calc
      _ = (upperBase.hi:ℝ)/1000000+
          max (0:ℝ) (-(rising.lo:ℝ))/1000000+(excursion:ℝ)/1000000 := by ring
      _ = (upperBase.hi:ℝ)/1000000+
          max (0:ℝ) (-(rising.lo:ℝ)/1000000)+(excursion:ℝ)/1000000 := by
        rw [real_max_zero_neg_scaled]
  have hminPart :
      min (0:ℝ) ((rising.lo:ℝ)/1000000)≤min (0:ℝ) (1-weight*(p/k)) :=
    min_le_min le_rfl hrising.1
  have hradPart :
      (|(gτ0+weight*gζ0)|+|(gτ1+weight*gζ1)|)/2≤(excursion:ℝ)/1000000 := hradius
  have hminimumIdentity :
      4-k/u+weight*(1-2*p/k)+min (0:ℝ) (1-weight*(p/k))-
          (|(gτ0+weight*gζ0)|+|(gτ1+weight*gζ1)|)/2 =
        4-k/u+weight-2*weight*(p/k)+min (0:ℝ) (1-weight*(p/k))-
          (|(gτ0+weight*gζ0)|+|(gτ1+weight*gζ1)|)/2 := by
    ring
  have hLowerToReal :
      ((minimum.lo:ℝ)/1000000+
        min (0:ℝ) ((rising.lo:ℝ)/1000000)-(excursion:ℝ)/1000000) ≤ τ+weight*ζ := by
    calc
      _ ≤ 4-k/u+weight*(1-2*p/k)+min (0:ℝ) (1-weight*(p/k))-
          (|(gτ0+weight*gζ0)|+|(gτ1+weight*gζ1)|)/2 := by
        linarith [hminimum.1,hminPart,hradPart]
      _ = 4-k/u+weight-2*weight*(p/k)+min (0:ℝ) (1-weight*(p/k))-
          (|(gτ0+weight*gζ0)|+|(gτ1+weight*gζ1)|)/2 := hminimumIdentity
      _ ≤ τ+weight*ζ := hreal.1
  have hnegRise : weight*(p/k)-1≤-(rising.lo:ℝ)/1000000 := by
    linarith [hrising.1]
  have hmaxPart :
      max (0:ℝ) (weight*(p/k)-1)≤max (0:ℝ) (-(rising.lo:ℝ)/1000000) :=
    max_le_max le_rfl hnegRise
  have hUpperToEndpoint :
      τ+weight*ζ≤((output.hi:ℤ):ℝ)/1000000 := by
    calc
      _ ≤ (upperBase.hi:ℝ)/1000000+
          max (0:ℝ) (-(rising.lo:ℝ)/1000000)+(excursion:ℝ)/1000000 := by
        linarith [hreal.2,hupperBase.2,hmaxPart,hradPart]
      _ = ((output.hi:ℤ):ℝ)/1000000 := hHiFormula.symm
  have hLowerEndpoint :
      ((output.lo:ℤ):ℝ)/1000000≤τ+weight*ζ := by
    rw [hLoFormula]
    exact hLowerToReal
  have hweightEqReal : (twiceWeight:ℝ)/2=weight := by
    dsimp [weight]
  have hUpperEndpoint :
      τ+(twiceWeight:ℝ)/2*ζ≤((output.hi:ℤ):ℝ)/1000000 := by
    calc
      τ+(twiceWeight:ℝ)/2*ζ = τ+weight*ζ := by rw [hweightEqReal]
      _ ≤ ((output.hi:ℤ):ℝ)/1000000 := hUpperToEndpoint
  change 0<twiceWeight ∧
    ((output.lo:ℝ)/1000000≤τ+(twiceWeight:ℝ)/2*ζ) ∧
    (τ+(twiceWeight:ℝ)/2*ζ≤(output.hi:ℝ)/1000000)
  exact ⟨hweight,hLowerEndpoint,hUpperEndpoint⟩

theorem polarCxxWallSupports_bound_initial_translation
    (gτ0 gτ1 gζ0 gζ1 u k p τ ζ
      va0 va1 vb0 vb1 vc0 vc1 ya yb yc xb : ℝ)
    (hu : 0<u) (hk : 0<k)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hvc0 : -1/2≤vc0 ∧ vc0≤1/2) (hvc1 : -1/2≤vc1 ∧ vc1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6) (hyc : 0≤yc ∧ yc≤6)
    (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+gτ0*va0+gτ1*va1=ya-1)
    (hτb : τ+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : ζ+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3))
    (hζc : ζ+gζ0*vc0+gζ1*vc1=-(p/k)*(yc-3)) :
    4-k/u-(|gτ0|+|gτ1|)/2≤τ ∧
    τ≤(|gτ0|+|gτ1|)/2 ∧
    1-(|gζ0|+|gζ1|)/2-3*|p/k|≤ζ ∧
    ζ≤(|gζ0|+|gζ1|)/2+3*|p/k| := by
  have hτaOffset := polarCxxAffineSquareOffset_bound gτ0 gτ1 va0 va1 hva0 hva1
  have hτbOffset := polarCxxAffineSquareOffset_bound gτ0 gτ1 vb0 vb1 hvb0 hvb1
  have hζbOffset := polarCxxAffineSquareOffset_bound gζ0 gζ1 vb0 vb1 hvb0 hvb1
  have hζcOffset := polarCxxAffineSquareOffset_bound gζ0 gζ1 vc0 vc1 hvc0 hvc1
  have hApos : 0<k/u := div_pos hk hu
  have hxbA : (k/u)*xb≤k/u := by
    calc
      (k/u)*xb ≤ (k/u)*1 := mul_le_mul_of_nonneg_left hxb.2 hApos.le
      _ = k/u := by ring
  have hτbFloor : 4-k/u≤yb-1-(k/u)*xb := by linarith [hyb.1,hxbA]
  have hqB : (p/k)*(yb-3)≤3*|p/k| := by
    have hybAbs : |yb-3|≤3 := abs_le.mpr ⟨by linarith [hyb.1],by linarith [hyb.2]⟩
    have hmul := mul_le_mul_of_nonneg_left hybAbs (abs_nonneg (p/k))
    calc
      (p/k)*(yb-3) ≤ |(p/k)*(yb-3)| := le_abs_self _
      _ = |p/k| * |yb-3| := abs_mul _ _
      _ ≤ 3*|p/k| := by nlinarith [hmul]
  have hqC : -(p/k)*(yc-3)≤3*|p/k| := by
    have hycAbs : |yc-3|≤3 := abs_le.mpr ⟨by linarith [hyc.1],by linarith [hyc.2]⟩
    have hmul := mul_le_mul_of_nonneg_left hycAbs (abs_nonneg (p/k))
    have hproduct : |(p/k)*(yc-3)|≤3*|p/k| := by
      rw [abs_mul]
      nlinarith [hmul]
    have hnegAbs : -((p/k)*(yc-3))≤|(p/k)*(yc-3)| := by
      let q := (p/k)*(yc-3)
      by_cases hq : 0≤q
      · rw [abs_of_nonneg hq]
        linarith
      · have hq' : q≤0 := le_of_not_ge hq
        rw [abs_of_nonpos hq']
    have hsyntax : -(p/k)*(yc-3)=-((p/k)*(yc-3)) := by ring
    rw [hsyntax]
    exact hnegAbs.trans hproduct
  have hτaAbs : |gτ0*va0+gτ1*va1|≤(|gτ0|+|gτ1|)/2 := hτaOffset
  have hτbAbs : |gτ0*vb0+gτ1*vb1|≤(|gτ0|+|gτ1|)/2 := hτbOffset
  have hζbAbs : |gζ0*vb0+gζ1*vb1|≤(|gζ0|+|gζ1|)/2 := hζbOffset
  have hζcAbs : |gζ0*vc0+gζ1*vc1|≤(|gζ0|+|gζ1|)/2 := hζcOffset
  refine ⟨?_,?_,?_,?_⟩
  · have hoffsetHi := (abs_le.mp hτbAbs).2
    linarith [hτb,hτbFloor]
  · have hoffsetLo := (abs_le.mp hτaAbs).1
    linarith [hτa,hya.2]
  · have hoffsetHi := (abs_le.mp hζbAbs).2
    linarith [hζb,hqB]
  · have hoffsetLo := (abs_le.mp hζcAbs).1
    linarith [hζc,hqC]

theorem polarCxxAllPlacements_contains_from_wall_supports
    (frame : PolarCxxLowPolarPlacementFrame)
    (frameExact : PolarCxxRealLowPolarPlacementFrame)
    (u k p τ ζ : ℝ)
    (va0 va1 vb0 vb1 vc0 vc1 ya yb yc xb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 frameExact.crossing0)
    (hcross1 : polarCxxContains frame.crossing1 frameExact.crossing1)
    (hlevel0 : polarCxxContains frame.level0 frameExact.level0)
    (hlevel1 : polarCxxContains frame.level1 frameExact.level1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hvc0 : -1/2≤vc0 ∧ vc0≤1/2) (hvc1 : -1/2≤vc1 ∧ vc1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6) (hyc : 0≤yc ∧ yc≤6)
    (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+frameExact.crossing0*va0+frameExact.crossing1*va1=ya-1)
    (hτb : τ+frameExact.crossing0*vb0+frameExact.crossing1*vb1=
      yb-1-(k/u)*xb)
    (hζb : ζ+frameExact.level0*vb0+frameExact.level1*vb1=
      1-(p/k)*(yb-3))
    (hζc : ζ+frameExact.level0*vc0+frameExact.level1*vc1=
      -(p/k)*(yc-3)) :
    polarCxxContains (polarCxxAllPlacements frame).crossing τ ∧
      polarCxxContains (polarCxxAllPlacements frame).level ζ := by
  have hu : 0<u := by
    have hpositive : 0<(frame.advance.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hadvancePos) (by norm_num)
    exact lt_of_lt_of_le hpositive hadvance.1
  have hk : 0<k := by
    have hpositive : 0<(frame.vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    exact lt_of_lt_of_le hpositive hvertical.1
  have hbounds := polarCxxWallSupports_bound_initial_translation
    frameExact.crossing0 frameExact.crossing1 frameExact.level0 frameExact.level1
    u k p τ ζ va0 va1 vb0 vb1 vc0 vc1 ya yb yc xb hu hk
    hva0 hva1 hvb0 hvb1 hvc0 hvc1 hya hyb hyc hxb hτa hτb hζb hζc
  exact polarCxxAllPlacements_contains_supported_translation frame u k p
    frameExact.crossing0 frameExact.crossing1 frameExact.level0 frameExact.level1 τ ζ
    hadvance hvertical hpitch hcross0 hcross1 hlevel0 hlevel1
    hadvancePos hverticalPos hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2

theorem polarCxxWallSupportedPlacementPruning_retains_point
    (frame : PolarCxxLowPolarPlacementFrame)
    (frameExact : PolarCxxRealLowPolarPlacementFrame)
    (supports : List PolarCxxPlacementSupport)
    (strips : List PolarCxxPlacementStrip) (result : PolarCxxPlacementBox)
    (u k p τ ζ : ℝ)
    (va0 va1 vb0 vb1 vc0 vc1 ya yb yc xb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 frameExact.crossing0)
    (hcross1 : polarCxxContains frame.crossing1 frameExact.crossing1)
    (hlevel0 : polarCxxContains frame.level0 frameExact.level0)
    (hlevel1 : polarCxxContains frame.level1 frameExact.level1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hvc0 : -1/2≤vc0 ∧ vc0≤1/2) (hvc1 : -1/2≤vc1 ∧ vc1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6) (hyc : 0≤yc ∧ yc≤6)
    (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+frameExact.crossing0*va0+frameExact.crossing1*va1=ya-1)
    (hτb : τ+frameExact.crossing0*vb0+frameExact.crossing1*vb1=
      yb-1-(k/u)*xb)
    (hζb : ζ+frameExact.level0*vb0+frameExact.level1*vb1=
      1-(p/k)*(yb-3))
    (hζc : ζ+frameExact.level0*vc0+frameExact.level1*vc1=
      -(p/k)*(yc-3))
    (hprune : polarCxxApplyPlacementPruning (polarCxxAllPlacements frame)
      supports strips = result)
    (hsupports : ∀ support ∈ supports,
      polarCxxPlacementSupportPointwise τ ζ support)
    (hstrips : ∀ strip ∈ strips,
      polarCxxPlacementStripPointwise τ ζ strip) :
    polarCxxContains result.crossing τ ∧ polarCxxContains result.level ζ := by
  have hinitial := polarCxxAllPlacements_contains_from_wall_supports frame frameExact
    u k p τ ζ va0 va1 vb0 vb1 vc0 vc1 ya yb yc xb
    hadvance hvertical hpitch hcross0 hcross1 hlevel0 hlevel1
    hadvancePos hverticalPos hva0 hva1 hvb0 hvb1 hvc0 hvc1 hya hyb hyc hxb
    hτa hτb hζb hζc
  exact polarCxxApplyPlacementPruning_retains_point
    (polarCxxAllPlacements frame) supports strips result τ ζ
    hinitial.1 hinitial.2 hprune hsupports hstrips

theorem polar_bounds_square_sound {lo hi : ℤ} {x : ℝ}
    (hordered : lo ≤ hi) (hlo : (lo : ℝ)/1000000 ≤ x)
    (hhi : x ≤ (hi : ℝ)/1000000) :
    (polarBoundsSquareLower lo hi : ℝ)/1000000 ≤ x^2 ∧
      x^2 ≤ (polarBoundsSquareUpper lo hi : ℝ)/1000000 := by
  have hminAbs := polar_bounds_min_abs_le_abs hordered hlo hhi
  have hmaxAbs := polar_bounds_max_abs_ge_abs hlo hhi
  have habsNonneg : 0 ≤ |x| := abs_nonneg x
  have hminNonneg : 0 ≤ (polarBoundsMinAbs lo hi : ℝ)/1000000 := by
    have h : 0 ≤ polarBoundsMinAbs lo hi := by
      unfold polarBoundsMinAbs
      exact le_max_left _ _
    positivity
  have hmaxNonneg : 0 ≤ (polarBoundsMaxAbs lo hi : ℝ)/1000000 := by
    have h : 0 ≤ polarBoundsMaxAbs lo hi := by
      unfold polarBoundsMaxAbs
      exact (abs_nonneg _).trans (le_max_left _ _)
    positivity
  have hminSq : ((polarBoundsMinAbs lo hi : ℝ)/1000000)^2 ≤ x^2 := by
    have hproduct := mul_nonneg (sub_nonneg.mpr hminAbs)
      (add_nonneg habsNonneg hminNonneg)
    nlinarith [hproduct, sq_abs x]
  have hmaxSq : x^2 ≤ ((polarBoundsMaxAbs lo hi : ℝ)/1000000)^2 := by
    have hproduct := mul_nonneg (sub_nonneg.mpr hmaxAbs)
      (add_nonneg hmaxNonneg habsNonneg)
    nlinarith [hproduct, sq_abs x]
  have hdownInt := polar_cxx_down_lower_all (polarBoundsMinAbs lo hi ^ 2)
    1000000 (by norm_num)
  have hdownReal : (1000000 : ℝ)*(polarBoundsSquareLower lo hi : ℝ) ≤
      (polarBoundsMinAbs lo hi : ℝ)^2 := by
    exact_mod_cast hdownInt
  have hdown : (polarBoundsSquareLower lo hi : ℝ)/1000000 ≤
      ((polarBoundsMinAbs lo hi : ℝ)/1000000)^2 := by
    calc
      (polarBoundsSquareLower lo hi : ℝ)/1000000 =
          ((1000000 : ℝ)*(polarBoundsSquareLower lo hi : ℝ))/(1000000^2) := by
        field_simp
      _ ≤ (polarBoundsMinAbs lo hi : ℝ)^2/(1000000^2) :=
        div_le_div_of_nonneg_right hdownReal (sq_nonneg (1000000 : ℝ))
      _ = ((polarBoundsMinAbs lo hi : ℝ)/1000000)^2 := by ring
  have hupInt := polar_cxx_up_upper_all (polarBoundsMaxAbs lo hi ^ 2)
    1000000 (by norm_num)
  have hupReal : (polarBoundsMaxAbs lo hi : ℝ)^2 ≤
      (1000000 : ℝ)*(polarBoundsSquareUpper lo hi : ℝ) := by
    exact_mod_cast hupInt
  have hup : ((polarBoundsMaxAbs lo hi : ℝ)/1000000)^2 ≤
      (polarBoundsSquareUpper lo hi : ℝ)/1000000 := by
    calc
      ((polarBoundsMaxAbs lo hi : ℝ)/1000000)^2 =
          (polarBoundsMaxAbs lo hi : ℝ)^2/(1000000^2) := by ring
      _ ≤ ((1000000 : ℝ)*(polarBoundsSquareUpper lo hi : ℝ))/(1000000^2) :=
        div_le_div_of_nonneg_right hupReal (sq_nonneg (1000000 : ℝ))
      _ = (polarBoundsSquareUpper lo hi : ℝ)/1000000 := by field_simp
  exact ⟨hdown.trans hminSq, hmaxSq.trans hup⟩

theorem polarCxxIntervalSquare_sound
    (interval : PolarCxxInterval) (value : ℝ)
    (hvalue : polarCxxContains interval value) :
    polarCxxContains (polarCxxIntervalSquare interval) (value^2) := by
  have hsq := polar_bounds_square_sound
    (polarCxxContains_interval_valid interval value hvalue) hvalue.1 hvalue.2
  simpa [polarCxxContains,polarCxxIntervalSquare] using hsq

theorem polarCxxInverseRootTwo_contains :
    polarCxxContains ⟨707106,707107⟩ (1/Real.sqrt 2) := by
  have hsqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtSq : (Real.sqrt 2)^2=2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hqPos : 0 < 1/Real.sqrt 2 := by positivity
  have hqSq : (1/Real.sqrt 2)^2=1/2 := by
    field_simp [ne_of_gt hsqrtPos]
    nlinarith [hsqrtSq]
  have hlow : (707106:ℝ)/1000000 ≤ 1/Real.sqrt 2 := by
    by_contra h
    have hlt : 1/Real.sqrt 2 < (707106:ℝ)/1000000 := lt_of_not_ge h
    have hsum : 0 < (707106:ℝ)/1000000 + 1/Real.sqrt 2 := by positivity
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    have hlowSq : ((707106:ℝ)/1000000)^2 < 1/2 := by norm_num
    nlinarith [hqSq,hlowSq,hprod]
  have hhigh : 1/Real.sqrt 2 ≤ (707107:ℝ)/1000000 := by
    by_contra h
    have hlt : (707107:ℝ)/1000000 < 1/Real.sqrt 2 := lt_of_not_ge h
    have hsum : 0 < (707107:ℝ)/1000000 + 1/Real.sqrt 2 := by positivity
    have hprod := mul_pos (sub_pos.mpr hlt) hsum
    have hhighSq : (1/2:ℝ) < ((707107:ℝ)/1000000)^2 := by norm_num
    nlinarith [hqSq,hhighSq,hprod]
  exact ⟨hlow,hhigh⟩

/-- The rows generated by `enclose_low_polar` contain the exact real row
coefficients for every advance, pitch and vertical component in their input
intervals. -/
theorem polarCxxLowPolarRows_sound
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (hu : polarCxxContains advance u) (hp : polarCxxContains pitch p)
    (hk : polarCxxContains vertical k)
    (hdenPos : 0 < (polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo) :
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).1.x
      (polarCxxRealLowPolarRows u p k).1.x ∧
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).1.y
      (polarCxxRealLowPolarRows u p k).1.y ∧
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).1.z
      (polarCxxRealLowPolarRows u p k).1.z ∧
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).2.x
      (polarCxxRealLowPolarRows u p k).2.x ∧
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).2.y
      (polarCxxRealLowPolarRows u p k).2.y ∧
    polarCxxContains (polarCxxLowPolarRows advance pitch vertical).2.z
      (polarCxxRealLowPolarRows u p k).2.z := by
  let oneI : PolarCxxInterval := ⟨1000000,1000000⟩
  let qI : PolarCxxInterval := ⟨707106,707107⟩
  let q : ℝ := 1/Real.sqrt 2
  let denominator := polarCxxIntervalAdd oneI vertical
  let xxInterval := polarCxxIntervalSub oneI
    (polarCxxIntervalDiv (polarCxxIntervalSquare advance) denominator)
  let xzInterval := polarCxxIntervalDiv
    (polarCxxIntervalMul (polarCxxIntervalNeg advance) pitch) denominator
  let zzInterval := polarCxxIntervalSub oneI
    (polarCxxIntervalDiv (polarCxxIntervalSquare pitch) denominator)
  let xxReal := 1-u^2/(1+k)
  let xzReal := (-u)*p/(1+k)
  let zzReal := 1-p^2/(1+k)
  have hone : polarCxxContains oneI 1 := by norm_num [oneI,polarCxxContains]
  have hq := polarCxxInverseRootTwo_contains
  have hdenominator := polarCxxIntervalAdd_sound oneI vertical 1 k hone hk
  have hsquareU := polarCxxIntervalSquare_sound advance u hu
  have hsquareP := polarCxxIntervalSquare_sound pitch p hp
  have hxxDivision := polarCxxIntervalDiv_sound
    (polarCxxIntervalSquare advance) denominator (u^2) (1+k)
    hsquareU hdenominator hdenPos
  have hxx := polarCxxIntervalSub_sound oneI
    (polarCxxIntervalDiv (polarCxxIntervalSquare advance) denominator)
    1 (u^2/(1+k)) hone hxxDivision
  have hnegativeU := polarCxxIntervalNeg_sound advance u hu
  have hnegativeProduct := polarCxxIntervalMul_sound
    (polarCxxIntervalNeg advance) pitch (-u) p hnegativeU hp
  have hxzDivision := polarCxxIntervalDiv_sound
    (polarCxxIntervalMul (polarCxxIntervalNeg advance) pitch) denominator
    ((-u)*p) (1+k) hnegativeProduct hdenominator hdenPos
  have hxz := hxzDivision
  have hzzDivision := polarCxxIntervalDiv_sound
    (polarCxxIntervalSquare pitch) denominator (p^2) (1+k)
    hsquareP hdenominator hdenPos
  have hzz := polarCxxIntervalSub_sound oneI
    (polarCxxIntervalDiv (polarCxxIntervalSquare pitch) denominator)
    1 (p^2/(1+k)) hone hzzDivision

  have hqContain : polarCxxContains qI q := by
    simpa [qI,q] using hq
  have hxxMinusXz := polarCxxIntervalSub_sound xxInterval xzInterval
    xxReal xzReal hxx hxz
  have hx0 := polarCxxIntervalMul_sound
    (polarCxxIntervalSub xxInterval xzInterval) qI (xxReal-xzReal) q hxxMinusXz hqContain
  have hpMinusHu := polarCxxIntervalSub_sound pitch advance p u hp hu
  have hy0 := polarCxxIntervalMul_sound (polarCxxIntervalSub pitch advance)
    qI (p-u) q hpMinusHu hqContain
  have hxzMinusZz := polarCxxIntervalSub_sound xzInterval zzInterval
    xzReal zzReal hxz hzz
  have hz0 := polarCxxIntervalMul_sound (polarCxxIntervalSub xzInterval zzInterval)
    qI (xzReal-zzReal) q hxzMinusZz hqContain

  have hxxPlusXz := polarCxxIntervalAdd_sound xxInterval xzInterval xxReal xzReal hxx hxz
  have hx1 := polarCxxIntervalMul_sound (polarCxxIntervalAdd xxInterval xzInterval)
    qI (xxReal+xzReal) q hxxPlusXz hqContain
  have huPlusHp := polarCxxIntervalAdd_sound advance pitch u p hu hp
  have huPlusHpQ := polarCxxIntervalMul_sound (polarCxxIntervalAdd advance pitch)
    qI (u+p) q huPlusHp hqContain
  have hy1 := polarCxxIntervalNeg_sound
    (polarCxxIntervalMul (polarCxxIntervalAdd advance pitch) qI) ((u+p)*q) huPlusHpQ
  have hxzPlusZz := polarCxxIntervalAdd_sound xzInterval zzInterval xzReal zzReal hxz hzz
  have hz1 := polarCxxIntervalMul_sound (polarCxxIntervalAdd xzInterval zzInterval)
    qI (xzReal+zzReal) q hxzPlusZz hqContain
  constructor
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hx0
  constructor
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hy0
  constructor
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hz0
  constructor
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hx1
  constructor
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hy1
  · simpa [polarCxxLowPolarRows,polarCxxRealLowPolarRows,oneI,qI,q,denominator,
      xxInterval,xzInterval,zzInterval,xxReal,xzReal,zzReal] using hz1

theorem polarCxxEncloseLowPolarFrame_sound
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (hu : polarCxxContains advance u) (hp : polarCxxContains pitch p)
    (hk : polarCxxContains vertical k)
    (hadvancePos : 0 < advance.lo) (hverticalPos : 0 < vertical.lo)
    (hverticalOnePlusPos :
      0 < (polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo) :
    let frame := polarCxxEncloseLowPolarFrame advance pitch vertical
    let exactFrame := polarCxxRealLowPolarPlacementFrame u p k
    polarCxxContains frame.row0.x exactFrame.row0.x ∧
    polarCxxContains frame.row0.y exactFrame.row0.y ∧
    polarCxxContains frame.row0.z exactFrame.row0.z ∧
    polarCxxContains frame.row1.x exactFrame.row1.x ∧
    polarCxxContains frame.row1.y exactFrame.row1.y ∧
    polarCxxContains frame.row1.z exactFrame.row1.z ∧
    polarCxxContains frame.crossing0 exactFrame.crossing0 ∧
    polarCxxContains frame.crossing1 exactFrame.crossing1 ∧
    polarCxxContains frame.level0 exactFrame.level0 ∧
    polarCxxContains frame.level1 exactFrame.level1 := by
  let rowsI := polarCxxLowPolarRows advance pitch vertical
  let rowsR := polarCxxRealLowPolarRows u p k
  let widthI := polarCxxIntervalDiv vertical advance
  let slopeI := polarCxxIntervalDiv pitch vertical
  let frame := polarCxxEncloseLowPolarFrame advance pitch vertical
  let exactFrame := polarCxxRealLowPolarPlacementFrame u p k
  have hrows := polarCxxLowPolarRows_sound advance pitch vertical u p k
    hu hp hk hverticalOnePlusPos
  have hwidth := polarCxxIntervalDiv_sound vertical advance k u hk hu hadvancePos
  have hslope := polarCxxIntervalDiv_sound pitch vertical p k hp hk hverticalPos
  have hcross0Mul := polarCxxIntervalMul_sound widthI rowsI.1.x
    (k/u) rowsR.1.x hwidth hrows.1
  have hcross0 := polarCxxIntervalSub_sound rowsI.1.y
    (polarCxxIntervalMul widthI rowsI.1.x) rowsR.1.y ((k/u)*rowsR.1.x)
    hrows.2.1 hcross0Mul
  have hcross1Mul := polarCxxIntervalMul_sound widthI rowsI.2.x
    (k/u) rowsR.2.x hwidth hrows.2.2.2.1
  have hcross1 := polarCxxIntervalSub_sound rowsI.2.y
    (polarCxxIntervalMul widthI rowsI.2.x) rowsR.2.y ((k/u)*rowsR.2.x)
    hrows.2.2.2.2.1 hcross1Mul
  have hlevel0Mul := polarCxxIntervalMul_sound slopeI rowsI.1.y
    (p/k) rowsR.1.y hslope hrows.2.1
  have hlevel0 := polarCxxIntervalSub_sound rowsI.1.z
    (polarCxxIntervalMul slopeI rowsI.1.y) rowsR.1.z ((p/k)*rowsR.1.y)
    hrows.2.2.1 hlevel0Mul
  have hlevel1Mul := polarCxxIntervalMul_sound slopeI rowsI.2.y
    (p/k) rowsR.2.y hslope hrows.2.2.2.2.1
  have hlevel1 := polarCxxIntervalSub_sound rowsI.2.z
    (polarCxxIntervalMul slopeI rowsI.2.y) rowsR.2.z ((p/k)*rowsR.2.y)
    hrows.2.2.2.2.2 hlevel1Mul
  dsimp [polarCxxEncloseLowPolarFrame,polarCxxRealLowPolarPlacementFrame] at *
  exact ⟨hrows.1,hrows.2.1,hrows.2.2.1,hrows.2.2.2.1,
    hrows.2.2.2.2.1,hrows.2.2.2.2.2,hcross0,hcross1,hlevel0,hlevel1⟩

/-- The C++ low-wall strip vertex intervals contain the exact four points
obtained from `y∈[lowerY,1]` and `z∈[lowerZ,upperZ]`. -/
theorem polarCxxLowWallSupportVertices_sound
    (frame : PolarCxxLowPolarPlacementFrame) (lowerY lowerZ upperZ : ℤ)
    (p k : ℝ)
    (hpitch : polarCxxContains frame.pitch p)
    (hvertical : polarCxxContains frame.vertical k)
    (hverticalPos : 0<frame.vertical.lo) :
    let yLo : ℝ := (lowerY:ℝ)/1000000
    let zLo : ℝ := (lowerZ:ℝ)/1000000
    let zHi : ℝ := (upperZ:ℝ)/1000000
    let vertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
    polarCxxContains vertices.v00.1 (yLo-1) ∧
    polarCxxContains vertices.v00.2 (zLo+(p/k)*(3-yLo)) ∧
    polarCxxContains vertices.v01.1 (yLo-1) ∧
    polarCxxContains vertices.v01.2 (zHi+(p/k)*(3-yLo)) ∧
    polarCxxContains vertices.v10.1 0 ∧
    polarCxxContains vertices.v10.2 (zLo+2*(p/k)) ∧
    polarCxxContains vertices.v11.1 0 ∧
    polarCxxContains vertices.v11.2 (zHi+2*(p/k)) := by
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let two : PolarCxxInterval := ⟨2000000,2000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let zero : PolarCxxInterval := ⟨0,0⟩
  let lowY : PolarCxxInterval := ⟨lowerY,lowerY⟩
  let wallZ : PolarCxxInterval := ⟨lowerZ,lowerZ⟩
  let highZ : PolarCxxInterval := ⟨upperZ,upperZ⟩
  let qInterval := polarCxxIntervalDiv frame.pitch frame.vertical
  let lowShift := polarCxxIntervalMul qInterval (polarCxxIntervalSub three lowY)
  let vertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  let yLo : ℝ := (lowerY:ℝ)/1000000
  let zLo : ℝ := (lowerZ:ℝ)/1000000
  let zHi : ℝ := (upperZ:ℝ)/1000000
  have hone : polarCxxContains one 1 := by norm_num [polarCxxContains,one]
  have htwo : polarCxxContains two 2 := by norm_num [polarCxxContains,two]
  have hthree : polarCxxContains three 3 := by norm_num [polarCxxContains,three]
  have hzero : polarCxxContains zero 0 := by norm_num [polarCxxContains,zero]
  have hlowY : polarCxxContains lowY yLo := by
    simp [polarCxxContains,lowY,yLo]
  have hwallZ : polarCxxContains wallZ zLo := by
    simp [polarCxxContains,wallZ,zLo]
  have hhighZ : polarCxxContains highZ zHi := by
    simp [polarCxxContains,highZ,zHi]
  have hq : polarCxxContains qInterval (p/k) :=
    polarCxxIntervalDiv_sound frame.pitch frame.vertical p k hpitch hvertical hverticalPos
  have hlowYMinus : polarCxxContains (polarCxxIntervalSub lowY one) (yLo-1) :=
    polarCxxIntervalSub_sound lowY one yLo 1 hlowY hone
  have hthreeMinusY : polarCxxContains (polarCxxIntervalSub three lowY) (3-yLo) :=
    polarCxxIntervalSub_sound three lowY 3 yLo hthree hlowY
  have hlowShift : polarCxxContains lowShift ((p/k)*(3-yLo)) :=
    polarCxxIntervalMul_sound qInterval (polarCxxIntervalSub three lowY)
      (p/k) (3-yLo) hq hthreeMinusY
  have hhighShift : polarCxxContains (polarCxxIntervalMul two qInterval)
      (2*(p/k)) := polarCxxIntervalMul_sound two qInterval 2 (p/k) htwo hq
  have hzLoShift : polarCxxContains (polarCxxIntervalAdd wallZ lowShift)
      (zLo+(p/k)*(3-yLo)) :=
    polarCxxIntervalAdd_sound wallZ lowShift zLo ((p/k)*(3-yLo)) hwallZ hlowShift
  have hzHiShift : polarCxxContains (polarCxxIntervalAdd highZ lowShift)
      (zHi+(p/k)*(3-yLo)) :=
    polarCxxIntervalAdd_sound highZ lowShift zHi ((p/k)*(3-yLo)) hhighZ hlowShift
  have hzLoTwo : polarCxxContains
      (polarCxxIntervalAdd wallZ (polarCxxIntervalMul two qInterval))
      (zLo+2*(p/k)) :=
    polarCxxIntervalAdd_sound wallZ (polarCxxIntervalMul two qInterval)
      zLo (2*(p/k)) hwallZ hhighShift
  have hzHiTwo : polarCxxContains
      (polarCxxIntervalAdd highZ (polarCxxIntervalMul two qInterval))
      (zHi+2*(p/k)) :=
    polarCxxIntervalAdd_sound highZ (polarCxxIntervalMul two qInterval)
      zHi (2*(p/k)) hhighZ hhighShift
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hlowYMinus
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzLoShift
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hlowYMinus
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzHiShift
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzero
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzLoTwo
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzero
  · simpa [vertices,polarCxxLowWallSupportVertices,one,two,three,zero,
      lowY,wallZ,highZ,qInterval,lowShift] using hzHiTwo

/-- Instantiate the generic corner-strip lemma at a lower x-wall contact. -/
theorem polarCxxLowWallSupportHullStripBound
    (frame : PolarCxxLowPolarPlacementFrame) (lowerY lowerZ upperZ dirCross dirLevel : ℤ)
    (p k tau zeta gτ0 gτ1 gζ0 gζ1 va0 va1 ya za : ℝ)
    (hpitch : polarCxxContains frame.pitch p)
    (hvertical : polarCxxContains frame.vertical k)
    (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hya : (lowerY:ℝ)/1000000≤ya ∧ ya≤1)
    (hza : (lowerZ:ℝ)/1000000≤za ∧ za≤(upperZ:ℝ)/1000000)
    (hτa : tau+gτ0*va0+gτ1*va1=ya-1)
    (hζa : zeta+gζ0*va0+gζ1*va1=za-(p/k)*(ya-3)) :
    ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v00
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v01
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v10
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v11).lo:ℝ)/1000000-
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 ≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
    (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ≤
      ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v00
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v01
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v10
      (polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ).v11).hi:ℝ)/1000000+
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 := by
  let alpha : ℝ := (dirCross:ℝ)/1000000
  let beta : ℝ := (dirLevel:ℝ)/1000000
  let aI : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let bI : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let yLo : ℝ := (lowerY:ℝ)/1000000
  let zLo : ℝ := (lowerZ:ℝ)/1000000
  let zHi : ℝ := (upperZ:ℝ)/1000000
  let vertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  have haI : polarCxxContains aI alpha := by simp [polarCxxContains,aI,alpha]
  have hbI : polarCxxContains bI beta := by simp [polarCxxContains,bI,beta]
  rcases polarCxxLowWallSupportVertices_sound frame lowerY lowerZ upperZ p k
    hpitch hvertical hverticalPos with
    ⟨h00x,h00y,h01x,h01y,h10x,h10y,h11x,h11y⟩
  have h00x' : polarCxxContains vertices.v00.1 (yLo-1) := by
    simpa [vertices,yLo,zLo,zHi] using h00x
  have h00y' : polarCxxContains vertices.v00.2 (zLo+(p/k)*(3-yLo)) := by
    simpa [vertices,yLo,zLo,zHi] using h00y
  have h01x' : polarCxxContains vertices.v01.1 (yLo-1) := by
    simpa [vertices,yLo,zLo,zHi] using h01x
  have h01y' : polarCxxContains vertices.v01.2 (zHi+(p/k)*(3-yLo)) := by
    simpa [vertices,yLo,zLo,zHi] using h01y
  have h10x' : polarCxxContains vertices.v10.1 0 := by
    simpa [vertices,yLo,zLo,zHi] using h10x
  have h10y' : polarCxxContains vertices.v10.2 (zLo+2*(p/k)) := by
    simpa [vertices,yLo,zLo,zHi] using h10y
  have h11x' : polarCxxContains vertices.v11.1 0 := by
    simpa [vertices,yLo,zLo,zHi] using h11x
  have h11y' : polarCxxContains vertices.v11.2 (zHi+2*(p/k)) := by
    simpa [vertices,yLo,zLo,zHi] using h11y
  have h00x'' : polarCxxContains vertices.v00.1 (1*yLo+0*zLo-1) := by
    exact polarCxxContains_congr (by ring) h00x'
  have h00y'' : polarCxxContains vertices.v00.2 (-(p/k)*yLo+1*zLo+3*(p/k)) := by
    exact polarCxxContains_congr (by ring) h00y'
  have h01x'' : polarCxxContains vertices.v01.1 (1*yLo+0*zHi-1) := by
    exact polarCxxContains_congr (by ring) h01x'
  have h01y'' : polarCxxContains vertices.v01.2 (-(p/k)*yLo+1*zHi+3*(p/k)) := by
    exact polarCxxContains_congr (by ring) h01y'
  have h10x'' : polarCxxContains vertices.v10.1 (1*1+0*zLo-1) := by
    exact polarCxxContains_congr (by ring) h10x'
  have h10y'' : polarCxxContains vertices.v10.2 (-(p/k)*1+1*zLo+3*(p/k)) := by
    exact polarCxxContains_congr (by ring) h10y'
  have h11x'' : polarCxxContains vertices.v11.1 (1*1+0*zHi-1) := by
    exact polarCxxContains_congr (by ring) h11x'
  have h11y'' : polarCxxContains vertices.v11.2 (-(p/k)*1+1*zHi+3*(p/k)) := by
    exact polarCxxContains_congr (by ring) h11y'
  have hτa' : tau+gτ0*va0+gτ1*va1=1*ya+0*za-1 := by
    simpa [sub_eq_add_neg] using hτa
  have hζa' : zeta+gζ0*va0+gζ1*va1=-(p/k)*ya+1*za+3*(p/k) := by
    calc
      zeta+gζ0*va0+gζ1*va1=za-(p/k)*(ya-3) := hζa
      _ = -(p/k)*ya+1*za+3*(p/k) := by ring
  exact polarCxxAffineContactStripBoundFromIntervalCorners
    aI bI vertices.v00 vertices.v01 vertices.v10 vertices.v11
    alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
    1 0 (-1) (-(p/k)) 1 (3*(p/k)) va0 va1 yLo 1 zLo zHi ya za
    haI hbI h00x'' h00y'' h01x'' h01y'' h10x'' h10y'' h11x'' h11y''
    hva0 hva1 hya.1 hya.2 hza.1 hza.2 hτa' hζa'

theorem polarCxxUpperWallSupportVertices_sound
    (frame : PolarCxxLowPolarPlacementFrame) (upperX upperY : ℤ)
    (u k p : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo) :
    let xLo : ℝ := (upperX:ℝ)/1000000
    let yHi : ℝ := (upperY:ℝ)/1000000
    let vertices := polarCxxUpperWallSupportVertices frame upperX upperY
    polarCxxContains vertices.v00.1 (5-1-(k/u)*xLo) ∧
    polarCxxContains vertices.v00.2 (1+(p/k)*(3-5)) ∧
    polarCxxContains vertices.v01.1 (5-1-(k/u)*1) ∧
    polarCxxContains vertices.v01.2 (1+(p/k)*(3-5)) ∧
    polarCxxContains vertices.v10.1 (yHi-1-(k/u)*xLo) ∧
    polarCxxContains vertices.v10.2 (1+(p/k)*(3-yHi)) ∧
    polarCxxContains vertices.v11.1 (yHi-1-(k/u)*1) ∧
    polarCxxContains vertices.v11.2 (1+(p/k)*(3-yHi)) := by
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let five : PolarCxxInterval := ⟨5000000,5000000⟩
  let upperXI : PolarCxxInterval := ⟨upperX,upperX⟩
  let upperYI : PolarCxxInterval := ⟨upperY,upperY⟩
  let xLo : ℝ := (upperX:ℝ)/1000000
  let yHi : ℝ := (upperY:ℝ)/1000000
  let qI := polarCxxIntervalDiv frame.pitch frame.vertical
  let widthI := polarCxxIntervalDiv frame.vertical frame.advance
  let upperCorner := fun xI yI =>
    (polarCxxIntervalSub (polarCxxIntervalSub yI one)
       (polarCxxIntervalMul widthI xI),
     polarCxxIntervalAdd one
       (polarCxxIntervalMul qI (polarCxxIntervalSub three yI)))
  let vertices := polarCxxUpperWallSupportVertices frame upperX upperY
  have hone : polarCxxContains one 1 := by norm_num [polarCxxContains,one]
  have hthree : polarCxxContains three 3 := by norm_num [polarCxxContains,three]
  have hfive : polarCxxContains five 5 := by norm_num [polarCxxContains,five]
  have hxI : polarCxxContains upperXI xLo := by
    simp [polarCxxContains,upperXI,xLo]
  have hyI : polarCxxContains upperYI yHi := by
    simp [polarCxxContains,upperYI,yHi]
  have hqI : polarCxxContains qI (p/k) :=
    polarCxxIntervalDiv_sound frame.pitch frame.vertical p k hpitch hvertical hverticalPos
  have hwidthI : polarCxxContains widthI (k/u) :=
    polarCxxIntervalDiv_sound frame.vertical frame.advance k u hvertical hadvance hadvancePos
  have hUpperCornerSound : ∀ xI yI xr yr,
      polarCxxContains xI xr → polarCxxContains yI yr →
      polarCxxContains (upperCorner xI yI).1 (yr-1-(k/u)*xr) ∧
      polarCxxContains (upperCorner xI yI).2 (1+(p/k)*(3-yr)) := by
    intro xI yI xr yr hxI' hyI'
    have hYMinusOne := polarCxxIntervalSub_sound yI one yr 1 hyI' hone
    have hWidthX := polarCxxIntervalMul_sound widthI xI (k/u) xr hwidthI hxI'
    have hX := polarCxxIntervalSub_sound (polarCxxIntervalSub yI one)
      (polarCxxIntervalMul widthI xI) (yr-1) ((k/u)*xr) hYMinusOne hWidthX
    have hThreeMinusY := polarCxxIntervalSub_sound three yI 3 yr hthree hyI'
    have hQProd := polarCxxIntervalMul_sound qI (polarCxxIntervalSub three yI)
      (p/k) (3-yr) hqI hThreeMinusY
    have hZ := polarCxxIntervalAdd_sound one
      (polarCxxIntervalMul qI (polarCxxIntervalSub three yI)) 1 ((p/k)*(3-yr))
      hone hQProd
    simpa [upperCorner] using And.intro hX hZ
  have h00 := hUpperCornerSound upperXI five xLo 5 hxI hfive
  have h01 := hUpperCornerSound one five 1 5 hone hfive
  have h10 := hUpperCornerSound upperXI upperYI xLo yHi hxI hyI
  have h11 := hUpperCornerSound one upperYI 1 yHi hone hyI
  have h01x : polarCxxContains vertices.v01.1 (5-1-k/u) := by
    simpa [vertices,polarCxxUpperWallSupportVertices,upperCorner,one,three,five,
      upperXI,upperYI,xLo,yHi,qI,widthI] using h01.1
  have h11x : polarCxxContains vertices.v11.1 (yHi-1-k/u) := by
    simpa [vertices,polarCxxUpperWallSupportVertices,upperCorner,one,three,five,
      upperXI,upperYI,xLo,yHi,qI,widthI] using h11.1
  simpa [vertices,polarCxxUpperWallSupportVertices,upperCorner,one,three,five,
    upperXI,upperYI,xLo,yHi,qI,widthI] using
      ⟨h00.1,h00.2,h01x,h01.2,h10.1,h10.2,h11x,h11.2⟩

/-- Pointwise strip bound contributed by the upper z-wall rectangle. -/
theorem polarCxxUpperWallSupportHullStripBound
    (frame : PolarCxxLowPolarPlacementFrame) (upperX upperY dirCross dirLevel : ℤ)
    (u k p tau zeta gτ0 gτ1 gζ0 gζ1 vb0 vb1 xb yb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hxb : (upperX:ℝ)/1000000≤xb ∧ xb≤1)
    (hyb : 5≤yb ∧ yb≤(upperY:ℝ)/1000000)
    (hτb : tau+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : zeta+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3)) :
    ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxUpperWallSupportVertices frame upperX upperY).v00
      (polarCxxUpperWallSupportVertices frame upperX upperY).v01
      (polarCxxUpperWallSupportVertices frame upperX upperY).v10
      (polarCxxUpperWallSupportVertices frame upperX upperY).v11).lo:ℝ)/1000000-
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 ≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
    (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ≤
      ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxUpperWallSupportVertices frame upperX upperY).v00
      (polarCxxUpperWallSupportVertices frame upperX upperY).v01
      (polarCxxUpperWallSupportVertices frame upperX upperY).v10
      (polarCxxUpperWallSupportVertices frame upperX upperY).v11).hi:ℝ)/1000000+
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 := by
  let alpha : ℝ := (dirCross:ℝ)/1000000
  let beta : ℝ := (dirLevel:ℝ)/1000000
  let aI : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let bI : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let xLo : ℝ := 5
  let xHi : ℝ := (upperY:ℝ)/1000000
  let yLo : ℝ := (upperX:ℝ)/1000000
  let yHi : ℝ := 1
  let vertices := polarCxxUpperWallSupportVertices frame upperX upperY
  let aSlope : ℝ := k/u
  let q : ℝ := p/k
  have haI : polarCxxContains aI alpha := by simp [polarCxxContains,aI,alpha]
  have hbI : polarCxxContains bI beta := by simp [polarCxxContains,bI,beta]
  rcases polarCxxUpperWallSupportVertices_sound frame upperX upperY u k p
    hadvance hvertical hpitch hadvancePos hverticalPos with
    ⟨h00x,h00z,h01x,h01z,h10x,h10z,h11x,h11z⟩
  have h00x' : polarCxxContains vertices.v00.1 (xLo-1-aSlope*yLo) := by
    simpa [vertices,xLo,xHi,yLo,yHi,aSlope] using h00x
  have h00z' : polarCxxContains vertices.v00.2 (-q*xLo+1+3*q) := by
    have h : polarCxxContains vertices.v00.2 (1+q*(3-xLo)) := by
      simpa [vertices,xLo,xHi,yLo,yHi,q] using h00z
    exact polarCxxContains_congr (by ring) h
  have h01x' : polarCxxContains vertices.v01.1 (xLo-1-aSlope*yHi) := by
    simpa [vertices,xLo,xHi,yLo,yHi,aSlope] using h01x
  have h01z' : polarCxxContains vertices.v01.2 (-q*xLo+1+3*q) := by
    have h : polarCxxContains vertices.v01.2 (1+q*(3-xLo)) := by
      simpa [vertices,xLo,xHi,yLo,yHi,q] using h01z
    exact polarCxxContains_congr (by ring) h
  have h10x' : polarCxxContains vertices.v10.1 (xHi-1-aSlope*yLo) := by
    simpa [vertices,xLo,xHi,yLo,yHi,aSlope] using h10x
  have h10z' : polarCxxContains vertices.v10.2 (-q*xHi+1+3*q) := by
    have h : polarCxxContains vertices.v10.2 (1+q*(3-xHi)) := by
      simpa [vertices,xLo,xHi,yLo,yHi,q] using h10z
    exact polarCxxContains_congr (by ring) h
  have h11x' : polarCxxContains vertices.v11.1 (xHi-1-aSlope*yHi) := by
    simpa [vertices,xLo,xHi,yLo,yHi,aSlope] using h11x
  have h11z' : polarCxxContains vertices.v11.2 (-q*xHi+1+3*q) := by
    have h : polarCxxContains vertices.v11.2 (1+q*(3-xHi)) := by
      simpa [vertices,xLo,xHi,yLo,yHi,q] using h11z
    exact polarCxxContains_congr (by ring) h
  have h00x'' : polarCxxContains vertices.v00.1 (1*xLo+(-aSlope)*yLo+(-1)) :=
    polarCxxContains_congr (by ring) h00x'
  have h01x'' : polarCxxContains vertices.v01.1 (1*xLo+(-aSlope)*yHi+(-1)) :=
    polarCxxContains_congr (by ring) h01x'
  have h10x'' : polarCxxContains vertices.v10.1 (1*xHi+(-aSlope)*yLo+(-1)) :=
    polarCxxContains_congr (by ring) h10x'
  have h11x'' : polarCxxContains vertices.v11.1 (1*xHi+(-aSlope)*yHi+(-1)) :=
    polarCxxContains_congr (by ring) h11x'
  have h00z'' : polarCxxContains vertices.v00.2
      ((-q)*xLo+0*yLo+(1+3*q)) := polarCxxContains_congr (by ring) h00z'
  have h01z'' : polarCxxContains vertices.v01.2
      ((-q)*xLo+0*yHi+(1+3*q)) := polarCxxContains_congr (by ring) h01z'
  have h10z'' : polarCxxContains vertices.v10.2
      ((-q)*xHi+0*yLo+(1+3*q)) := polarCxxContains_congr (by ring) h10z'
  have h11z'' : polarCxxContains vertices.v11.2
      ((-q)*xHi+0*yHi+(1+3*q)) := polarCxxContains_congr (by ring) h11z'
  have hτb' : tau+gτ0*vb0+gτ1*vb1=1*yb-aSlope*xb-1 := by
    calc
      tau+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb := hτb
      _ = 1*yb-aSlope*xb-1 := by dsimp [aSlope]; ring
  have hτb'' : tau+gτ0*vb0+gτ1*vb1=1*yb+(-aSlope)*xb+(-1) := by
    calc
      tau+gτ0*vb0+gτ1*vb1=1*yb-aSlope*xb-1 := hτb'
      _ = 1*yb+(-aSlope)*xb+(-1) := by ring
  have hζb' : zeta+gζ0*vb0+gζ1*vb1=(-q)*yb+0*xb+(1+3*q) := by
    calc
      zeta+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3) := hζb
      _ = (-q)*yb+0*xb+(1+3*q) := by dsimp [q]; ring
  exact polarCxxAffineContactStripBoundFromIntervalCorners
    aI bI vertices.v00 vertices.v01 vertices.v10 vertices.v11
    alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
    1 (-aSlope) (-1) (-q) 0 (1+3*q) vb0 vb1 xLo xHi yLo yHi yb xb
    haI hbI h00x'' h00z'' h01x'' h01z'' h10x'' h10z'' h11x'' h11z''
    hvb0 hvb1 hyb.1 hyb.2 hxb.1 hxb.2 hτb'' hζb'

theorem polarCxxFloorSupportVertices_sound
    (frame : PolarCxxLowPolarPlacementFrame) (floorY : ℤ)
    (u k p : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo) :
    let yLo : ℝ := (floorY:ℝ)/1000000
    let vertices := polarCxxFloorSupportVertices frame floorY
    polarCxxContains vertices.v00.1 (yLo-1-k/u) ∧
    polarCxxContains vertices.v00.2 ((p/k)*(3-yLo)) ∧
    polarCxxContains vertices.v01.1 (yLo-1) ∧
    polarCxxContains vertices.v01.2 ((p/k)*(3-yLo)) ∧
    polarCxxContains vertices.v10.1 (5-k/u) ∧
    polarCxxContains vertices.v10.2 (-3*(p/k)) ∧
    polarCxxContains vertices.v11.1 5 ∧
    polarCxxContains vertices.v11.2 (-3*(p/k)) := by
  let one : PolarCxxInterval := ⟨1000000,1000000⟩
  let three : PolarCxxInterval := ⟨3000000,3000000⟩
  let five : PolarCxxInterval := ⟨5000000,5000000⟩
  let height : PolarCxxInterval := ⟨floorY,floorY⟩
  let qI := polarCxxIntervalDiv frame.pitch frame.vertical
  let widthI := polarCxxIntervalDiv frame.vertical frame.advance
  let bottom := polarCxxIntervalSub height one
  let zAtLow := polarCxxIntervalMul qI (polarCxxIntervalSub three height)
  let zAtHigh := polarCxxIntervalNeg (polarCxxIntervalMul three qI)
  let vertices := polarCxxFloorSupportVertices frame floorY
  let yLo : ℝ := (floorY:ℝ)/1000000
  have hone : polarCxxContains one 1 := by norm_num [polarCxxContains,one]
  have hthree : polarCxxContains three 3 := by norm_num [polarCxxContains,three]
  have hfive : polarCxxContains five 5 := by norm_num [polarCxxContains,five]
  have hheight : polarCxxContains height yLo := by
    simp [polarCxxContains,height,yLo]
  have hqI : polarCxxContains qI (p/k) :=
    polarCxxIntervalDiv_sound frame.pitch frame.vertical p k hpitch hvertical hverticalPos
  have hwidthI : polarCxxContains widthI (k/u) :=
    polarCxxIntervalDiv_sound frame.vertical frame.advance k u hvertical hadvance hadvancePos
  have hbottom : polarCxxContains bottom (yLo-1) :=
    polarCxxIntervalSub_sound height one yLo 1 hheight hone
  have hthreeMinusY : polarCxxContains (polarCxxIntervalSub three height) (3-yLo) :=
    polarCxxIntervalSub_sound three height 3 yLo hthree hheight
  have hzAtLow : polarCxxContains zAtLow ((p/k)*(3-yLo)) :=
    polarCxxIntervalMul_sound qI (polarCxxIntervalSub three height)
      (p/k) (3-yLo) hqI hthreeMinusY
  have hthreeQ : polarCxxContains (polarCxxIntervalMul three qI) (3*(p/k)) :=
    polarCxxIntervalMul_sound three qI 3 (p/k) hthree hqI
  have hzAtHigh : polarCxxContains zAtHigh (-3*(p/k)) := by
    simpa [zAtHigh,polarCxxFloorSupportVertices] using
      polarCxxIntervalNeg_sound (polarCxxIntervalMul three qI) (3*(p/k)) hthreeQ
  have hbottomWidth : polarCxxContains (polarCxxIntervalSub bottom widthI)
      (yLo-1-k/u) := polarCxxIntervalSub_sound bottom widthI (yLo-1) (k/u)
        hbottom hwidthI
  have hfiveWidth : polarCxxContains (polarCxxIntervalSub five widthI)
      (5-k/u) := polarCxxIntervalSub_sound five widthI 5 (k/u) hfive hwidthI
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hbottomWidth
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hzAtLow
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hbottom
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hzAtLow
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hfiveWidth
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hzAtHigh
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hfive
  · simpa [vertices,polarCxxFloorSupportVertices,one,three,five,height,qI,
      widthI,bottom,zAtLow,zAtHigh,yLo] using hzAtHigh

/-- Pointwise strip bound contributed by the floor-support rectangle. The
source array orders x=1 before x=0, so the geometric rectangle arguments swap
the first two and last two vertices; their hull is unchanged. -/
theorem polarCxxFloorSupportHullStripBound
    (frame : PolarCxxLowPolarPlacementFrame) (floorY dirCross dirLevel : ℤ)
    (u k p tau zeta gτ0 gτ1 gζ0 gζ1 vc0 vc1 xc yc : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hvc0 : -1/2≤vc0 ∧ vc0≤1/2) (hvc1 : -1/2≤vc1 ∧ vc1≤1/2)
    (hxc : 0≤xc ∧ xc≤1)
    (hyc : (floorY:ℝ)/1000000≤yc ∧ yc≤6)
    (hτc : tau+gτ0*vc0+gτ1*vc1=yc-1-(k/u)*xc)
    (hζc : zeta+gζ0*vc0+gζ1*vc1=-(p/k)*(yc-3)) :
    ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxFloorSupportVertices frame floorY).v00
      (polarCxxFloorSupportVertices frame floorY).v01
      (polarCxxFloorSupportVertices frame floorY).v10
      (polarCxxFloorSupportVertices frame floorY).v11).lo:ℝ)/1000000-
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 ≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
    (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ≤
      ((polarCxxSupportVerticesHull4 ⟨dirCross,dirCross⟩ ⟨dirLevel,dirLevel⟩
      (polarCxxFloorSupportVertices frame floorY).v00
      (polarCxxFloorSupportVertices frame floorY).v01
      (polarCxxFloorSupportVertices frame floorY).v10
      (polarCxxFloorSupportVertices frame floorY).v11).hi:ℝ)/1000000+
        (|( (dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0)|+
          |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2 := by
  let alpha : ℝ := (dirCross:ℝ)/1000000
  let beta : ℝ := (dirLevel:ℝ)/1000000
  let aI : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let bI : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let xLo : ℝ := (floorY:ℝ)/1000000
  let xHi : ℝ := 6
  let yLo : ℝ := 0
  let yHi : ℝ := 1
  let sourceVertices := polarCxxFloorSupportVertices frame floorY
  let logicalVertices : PolarCxxSupportVertexQuad :=
    ⟨sourceVertices.v01,sourceVertices.v00,sourceVertices.v11,sourceVertices.v10⟩
  let aSlope : ℝ := k/u
  let q : ℝ := p/k
  have haI : polarCxxContains aI alpha := by simp [polarCxxContains,aI,alpha]
  have hbI : polarCxxContains bI beta := by simp [polarCxxContains,bI,beta]
  rcases polarCxxFloorSupportVertices_sound frame floorY u k p
    hadvance hvertical hpitch hadvancePos hverticalPos with
    ⟨hS00x,hS00z,hS01x,hS01z,hS10x,hS10z,hS11x,hS11z⟩
  have h00x' : polarCxxContains logicalVertices.v00.1 (xLo-1) := by
    simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS01x
  have h00z' : polarCxxContains logicalVertices.v00.2 (-q*xLo+3*q) := by
    have h : polarCxxContains logicalVertices.v00.2 (q*(3-xLo)) := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS01z
    exact polarCxxContains_congr (by ring) h
  have h01x' : polarCxxContains logicalVertices.v01.1 (xLo-1-aSlope) := by
    simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi,aSlope] using hS00x
  have h01z' : polarCxxContains logicalVertices.v01.2 (-q*xLo+3*q) := by
    have h : polarCxxContains logicalVertices.v01.2 (q*(3-xLo)) := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS00z
    exact polarCxxContains_congr (by ring) h
  have h10x' : polarCxxContains logicalVertices.v10.1 (xHi-1) := by
    have h : polarCxxContains logicalVertices.v10.1 5 := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS11x
    exact polarCxxContains_congr (by norm_num [xHi]) h
  have h10z' : polarCxxContains logicalVertices.v10.2 (-q*xHi+3*q) := by
    have h : polarCxxContains logicalVertices.v10.2 (-3*q) := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS11z
    exact polarCxxContains_congr (by ring) h
  have h11x' : polarCxxContains logicalVertices.v11.1 (xHi-1-aSlope) := by
    have h : polarCxxContains logicalVertices.v11.1 (5-aSlope) := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi,aSlope] using hS10x
    exact polarCxxContains_congr (by dsimp [xHi]; ring) h
  have h11z' : polarCxxContains logicalVertices.v11.2 (-q*xHi+3*q) := by
    have h : polarCxxContains logicalVertices.v11.2 (-3*q) := by
      simpa [logicalVertices,sourceVertices,xLo,xHi,yLo,yHi] using hS10z
    exact polarCxxContains_congr (by ring) h
  have h00x'' : polarCxxContains logicalVertices.v00.1
      (1*xLo+(-aSlope)*yLo+(-1)) := polarCxxContains_congr (by ring) h00x'
  have h01x'' : polarCxxContains logicalVertices.v01.1
      (1*xLo+(-aSlope)*yHi+(-1)) := polarCxxContains_congr (by ring) h01x'
  have h10x'' : polarCxxContains logicalVertices.v10.1
      (1*xHi+(-aSlope)*yLo+(-1)) := polarCxxContains_congr (by ring) h10x'
  have h11x'' : polarCxxContains logicalVertices.v11.1
      (1*xHi+(-aSlope)*yHi+(-1)) := polarCxxContains_congr (by ring) h11x'
  have h00z'' : polarCxxContains logicalVertices.v00.2
      ((-q)*xLo+0*yLo+3*q) := polarCxxContains_congr (by ring) h00z'
  have h01z'' : polarCxxContains logicalVertices.v01.2
      ((-q)*xLo+0*yHi+3*q) := polarCxxContains_congr (by ring) h01z'
  have h10z'' : polarCxxContains logicalVertices.v10.2
      ((-q)*xHi+0*yLo+3*q) := polarCxxContains_congr (by ring) h10z'
  have h11z'' : polarCxxContains logicalVertices.v11.2
      ((-q)*xHi+0*yHi+3*q) := polarCxxContains_congr (by ring) h11z'
  have hτc' : tau+gτ0*vc0+gτ1*vc1=1*yc+(-aSlope)*xc+(-1) := by
    calc
      tau+gτ0*vc0+gτ1*vc1=yc-1-(k/u)*xc := hτc
      _ = 1*yc+(-aSlope)*xc+(-1) := by dsimp [aSlope]; ring
  have hζc' : zeta+gζ0*vc0+gζ1*vc1=(-q)*yc+0*xc+3*q := by
    calc
      zeta+gζ0*vc0+gζ1*vc1=-(p/k)*(yc-3) := hζc
      _ = (-q)*yc+0*xc+3*q := by dsimp [q]; ring
  have hlogical := polarCxxAffineContactStripBoundFromIntervalCorners
    aI bI logicalVertices.v00 logicalVertices.v01 logicalVertices.v10 logicalVertices.v11
    alpha beta tau zeta gτ0 gτ1 gζ0 gζ1
    1 (-aSlope) (-1) (-q) 0 (3*q) vc0 vc1 xLo xHi yLo yHi yc xc
    haI hbI h00x'' h00z'' h01x'' h01z'' h10x'' h10z'' h11x'' h11z''
    hvc0 hvc1 hyc.1 hyc.2 hxc.1 hxc.2 hτc' hζc'
  have hHullEq :
      polarCxxSupportVerticesHull4 aI bI logicalVertices.v00 logicalVertices.v01
        logicalVertices.v10 logicalVertices.v11 =
      polarCxxSupportVerticesHull4 aI bI sourceVertices.v00 sourceVertices.v01
        sourceVertices.v10 sourceVertices.v11 := by
    dsimp [logicalVertices,sourceVertices]
    exact polarCxxSupportVerticesHull4_swap_pairs aI bI
      (polarCxxFloorSupportVertices frame floorY).v00
      (polarCxxFloorSupportVertices frame floorY).v01
      (polarCxxFloorSupportVertices frame floorY).v10
      (polarCxxFloorSupportVertices frame floorY).v11
  simpa [hHullEq,sourceVertices,alpha,beta] using hlogical

/-- Conditional end-to-end soundness of the actual low/high/floor
`PlacementStrip`: the three wall contacts and their source vertex enclosures
imply the pointwise premise consumed by pruning. -/
theorem polarCxxWallSupportStripWithFloor_from_contacts
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY floorY dirCross dirLevel : ℤ)
    (u k p tau zeta gτ0 gτ1 gζ0 gζ1 : ℝ)
    (va0 va1 ya za vb0 vb1 xb yb vc0 vc1 xc yc : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 gτ0)
    (hcross1 : polarCxxContains frame.crossing1 gτ1)
    (hlevel0 : polarCxxContains frame.level0 gζ0)
    (hlevel1 : polarCxxContains frame.level1 gζ1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hvc0 : -1/2≤vc0 ∧ vc0≤1/2) (hvc1 : -1/2≤vc1 ∧ vc1≤1/2)
    (hya : (lowerY:ℝ)/1000000≤ya ∧ ya≤1)
    (hza : (lowerZ:ℝ)/1000000≤za ∧ za≤(upperZ:ℝ)/1000000)
    (hxb : (upperX:ℝ)/1000000≤xb ∧ xb≤1)
    (hyb : 5≤yb ∧ yb≤(upperY:ℝ)/1000000)
    (hxc : 0≤xc ∧ xc≤1)
    (hyc : (floorY:ℝ)/1000000≤yc ∧ yc≤6)
    (hτa : tau+gτ0*va0+gτ1*va1=ya-1)
    (hζa : zeta+gζ0*va0+gζ1*va1=za-(p/k)*(ya-3))
    (hτb : tau+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : zeta+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3))
    (hτc : tau+gτ0*vc0+gτ1*vc1=yc-1-(k/u)*xc)
    (hζc : zeta+gζ0*vc0+gζ1*vc1=-(p/k)*(yc-3)) :
    polarCxxPlacementStripPointwise tau zeta
      (polarCxxWallSupportStripWithFloor frame lowerY lowerZ upperZ
        upperX upperY floorY dirCross dirLevel) := by
  let alpha : ℝ := (dirCross:ℝ)/1000000
  let beta : ℝ := (dirLevel:ℝ)/1000000
  let aI : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let bI : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let lowVertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  let highVertices := polarCxxUpperWallSupportVertices frame upperX upperY
  let floorVertices := polarCxxFloorSupportVertices frame floorY
  let lowHull := polarCxxSupportVerticesHull4 aI bI
    lowVertices.v00 lowVertices.v01 lowVertices.v10 lowVertices.v11
  let highHull := polarCxxSupportVerticesHull4 aI bI
    highVertices.v00 highVertices.v01 highVertices.v10 highVertices.v11
  let floorHull := polarCxxSupportVerticesHull4 aI bI
    floorVertices.v00 floorVertices.v01 floorVertices.v10 floorVertices.v11
  let reach := polarCxxWallSupportReach frame dirCross dirLevel
  let expansion :=
    (|(dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0|+
      |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2
  have hLowRaw := polarCxxLowWallSupportHullStripBound
    frame lowerY lowerZ upperZ dirCross dirLevel p k tau zeta
    gτ0 gτ1 gζ0 gζ1 va0 va1 ya za hpitch hvertical hverticalPos
    hva0 hva1 hya hza hτa hζa
  have hHighRaw := polarCxxUpperWallSupportHullStripBound
    frame upperX upperY dirCross dirLevel u k p tau zeta
    gτ0 gτ1 gζ0 gζ1 vb0 vb1 xb yb hadvance hvertical hpitch
    hadvancePos hverticalPos hvb0 hvb1 hxb hyb hτb hζb
  have hFloorRaw := polarCxxFloorSupportHullStripBound
    frame floorY dirCross dirLevel u k p tau zeta
    gτ0 gτ1 gζ0 gζ1 vc0 vc1 xc yc hadvance hvertical hpitch
    hadvancePos hverticalPos hvc0 hvc1 hxc hyc hτc hζc
  have hLow : (lowHull.lo:ℝ)/1000000-expansion≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (lowHull.hi:ℝ)/1000000+expansion := by
    simpa [lowHull,lowVertices,aI,bI,alpha,beta,expansion] using hLowRaw
  have hHigh : (highHull.lo:ℝ)/1000000-expansion≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (highHull.hi:ℝ)/1000000+expansion := by
    simpa [highHull,highVertices,aI,bI,alpha,beta,expansion] using hHighRaw
  have hFloor : (floorHull.lo:ℝ)/1000000-expansion≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (floorHull.hi:ℝ)/1000000+expansion := by
    simpa [floorHull,floorVertices,aI,bI,alpha,beta,expansion] using hFloorRaw
  have hExpansion : expansion≤(reach:ℝ)/1000000 := by
    dsimp [reach,expansion]
    exact polarCxxWallSupportReach_sound frame dirCross dirLevel
      ((dirCross:ℝ)/1000000) ((dirLevel:ℝ)/1000000)
      gτ0 gτ1 gζ0 gζ1 hcross0 hcross1 hlevel0 hlevel1 rfl rfl
  have hStrip : polarCxxWallSupportStripWithFloor frame lowerY lowerZ upperZ
      upperX upperY floorY dirCross dirLevel =
      ⟨aI,bI,polarCxxIntersectSupportHullsWithReach lowHull highHull floorHull reach⟩ := by
    rfl
  exact polarCxxWallSupportStripWithFloor_pointwise_of_hull_bounds
    frame lowerY lowerZ upperZ upperX upperY floorY dirCross dirLevel
    lowHull highHull floorHull reach tau zeta expansion hStrip hExpansion
    hLow hHigh hFloor

/-- The no-floor branch used by the full-band C++ run is strip-sound from
only the ordered lower/upper wall contacts. -/
theorem polarCxxWallSupportStripWithoutFloor_from_contacts
    (frame : PolarCxxLowPolarPlacementFrame)
    (lowerY lowerZ upperZ upperX upperY dirCross dirLevel : ℤ)
    (u k p tau zeta gτ0 gτ1 gζ0 gζ1 va0 va1 ya za vb0 vb1 xb yb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 gτ0)
    (hcross1 : polarCxxContains frame.crossing1 gτ1)
    (hlevel0 : polarCxxContains frame.level0 gζ0)
    (hlevel1 : polarCxxContains frame.level1 gζ1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : (lowerY:ℝ)/1000000≤ya ∧ ya≤1)
    (hza : (lowerZ:ℝ)/1000000≤za ∧ za≤(upperZ:ℝ)/1000000)
    (hxb : (upperX:ℝ)/1000000≤xb ∧ xb≤1)
    (hyb : 5≤yb ∧ yb≤(upperY:ℝ)/1000000)
    (hτa : tau+gτ0*va0+gτ1*va1=ya-1)
    (hζa : zeta+gζ0*va0+gζ1*va1=za-(p/k)*(ya-3))
    (hτb : tau+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : zeta+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3)) :
    polarCxxPlacementStripPointwise tau zeta
      (polarCxxWallSupportStripWithoutFloor frame lowerY lowerZ upperZ
        upperX upperY dirCross dirLevel) := by
  let alpha : ℝ := (dirCross:ℝ)/1000000
  let beta : ℝ := (dirLevel:ℝ)/1000000
  let aI : PolarCxxInterval := ⟨dirCross,dirCross⟩
  let bI : PolarCxxInterval := ⟨dirLevel,dirLevel⟩
  let lowVertices := polarCxxLowWallSupportVertices frame lowerY lowerZ upperZ
  let highVertices := polarCxxUpperWallSupportVertices frame upperX upperY
  let lowHull := polarCxxSupportVerticesHull4 aI bI
    lowVertices.v00 lowVertices.v01 lowVertices.v10 lowVertices.v11
  let highHull := polarCxxSupportVerticesHull4 aI bI
    highVertices.v00 highVertices.v01 highVertices.v10 highVertices.v11
  let reach := polarCxxWallSupportReach frame dirCross dirLevel
  let expansion :=
    (|(dirCross:ℝ)/1000000*gτ0+(dirLevel:ℝ)/1000000*gζ0|+
      |(dirCross:ℝ)/1000000*gτ1+(dirLevel:ℝ)/1000000*gζ1|)/2
  have hLowRaw := polarCxxLowWallSupportHullStripBound
    frame lowerY lowerZ upperZ dirCross dirLevel p k tau zeta
    gτ0 gτ1 gζ0 gζ1 va0 va1 ya za hpitch hvertical hverticalPos
    hva0 hva1 hya hza hτa hζa
  have hHighRaw := polarCxxUpperWallSupportHullStripBound
    frame upperX upperY dirCross dirLevel u k p tau zeta
    gτ0 gτ1 gζ0 gζ1 vb0 vb1 xb yb hadvance hvertical hpitch
    hadvancePos hverticalPos hvb0 hvb1 hxb hyb hτb hζb
  have hLow : (lowHull.lo:ℝ)/1000000-expansion≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (lowHull.hi:ℝ)/1000000+expansion := by
    simpa [lowHull,lowVertices,aI,bI,alpha,beta,expansion] using hLowRaw
  have hHigh : (highHull.lo:ℝ)/1000000-expansion≤
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta ∧
      (dirCross:ℝ)/1000000*tau+(dirLevel:ℝ)/1000000*zeta≤
        (highHull.hi:ℝ)/1000000+expansion := by
    simpa [highHull,highVertices,aI,bI,alpha,beta,expansion] using hHighRaw
  have hExpansion : expansion≤(reach:ℝ)/1000000 := by
    dsimp [reach,expansion]
    exact polarCxxWallSupportReach_sound frame dirCross dirLevel
      ((dirCross:ℝ)/1000000) ((dirLevel:ℝ)/1000000)
      gτ0 gτ1 gζ0 gζ1 hcross0 hcross1 hlevel0 hlevel1 rfl rfl
  have hStrip : polarCxxWallSupportStripWithoutFloor frame lowerY lowerZ upperZ
      upperX upperY dirCross dirLevel =
      ⟨aI,bI,polarCxxIntersectTwoSupportHullsWithReach lowHull highHull reach⟩ := by
    rfl
  exact polarCxxWallSupportStripWithoutFloor_pointwise_of_hull_bounds
    frame lowerY lowerZ upperZ upperX upperY dirCross dirLevel
    lowHull highHull reach tau zeta expansion hStrip hExpansion hLow hHigh

theorem polarCxxAxisXAtThree_sound
    (frame : PolarCxxLowPolarPlacementFrame)
    (crossing : PolarCxxInterval) (u k exactCrossing : ℝ)
    (hu : polarCxxContains frame.advance u)
    (hk : polarCxxContains frame.vertical k)
    (hcrossing : polarCxxContains crossing exactCrossing)
    (hverticalPos : 0 < frame.vertical.lo) :
    polarCxxContains (polarCxxAxisXAtThree frame crossing)
      ((2-exactCrossing)*u/k) := by
  have htwo : polarCxxContains ⟨2000000,2000000⟩ 2 := by
    norm_num [polarCxxContains]
  have hoffset := polarCxxIntervalSub_sound ⟨2000000,2000000⟩ crossing
    2 exactCrossing htwo hcrossing
  have halong := polarCxxIntervalMul_sound
    (polarCxxIntervalSub ⟨2000000,2000000⟩ crossing) frame.advance
    (2-exactCrossing) u hoffset hu
  exact polarCxxIntervalDiv_sound
    (polarCxxIntervalMul (polarCxxIntervalSub ⟨2000000,2000000⟩ crossing)
      frame.advance)
    frame.vertical ((2-exactCrossing)*u) k halong hk hverticalPos

/-- Concrete low-polar `Frame` formulas and `axis_x_at_three` instantiate the
witness-pass certificate whenever their inputs enclose the exact orientation
and placement values. -/
theorem polarCxxEncloseLowPolarPlacedWitnessCertificate
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (crossing level : PolarCxxInterval) (crossingValue levelValue : ℝ)
    (exactRow0 exactRow1 : PolarCxxExactWitnessRow)
    (output : PolarCxxWitnessState)
    (lowerHeight lowerZ upperHeight upperX : ℝ)
    (hu : polarCxxContains advance u) (hp : polarCxxContains pitch p)
    (hk : polarCxxContains vertical k)
    (hadvancePos : 0 < advance.lo) (hverticalPos : 0 < vertical.lo)
    (hverticalOnePlusPos :
      0 < (polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo)
    (hcrossing : polarCxxContains crossing crossingValue)
    (hlevel : polarCxxContains level levelValue)
    (hexactRow0 : exactRow0.x=(polarCxxRealLowPolarRows u p k).1.x ∧
      exactRow0.y=(polarCxxRealLowPolarRows u p k).1.y ∧
      exactRow0.z=(polarCxxRealLowPolarRows u p k).1.z)
    (hexactRow1 : exactRow1.x=(polarCxxRealLowPolarRows u p k).2.x ∧
      exactRow1.y=(polarCxxRealLowPolarRows u p k).2.y ∧
      exactRow1.z=(polarCxxRealLowPolarRows u p k).2.z)
    (hlowerStart : -3 ≤ lowerHeight ∧ lowerHeight ≤ -2)
    (hlowerZStart : 0 ≤ lowerZ ∧ lowerZ ≤ 1)
    (hupperStart : 2 ≤ upperHeight ∧ upperHeight ≤ 3)
    (hupperXStart : 0 ≤ upperX ∧ upperX ≤ 1)
    (hcontact0 : PolarCxxExactWitnessContact
      exactRow0 ((2-crossingValue)*u/k) levelValue
      lowerHeight lowerZ upperHeight upperX)
    (hcontact1 : PolarCxxExactWitnessContact
      exactRow1 ((2-crossingValue)*u/k) levelValue
      lowerHeight lowerZ upperHeight upperX)
    (hpass : polarCxxPlacedWitnessPass
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1
      (polarCxxAxisXAtThree (polarCxxEncloseLowPolarFrame advance pitch vertical) crossing)
      level output) :
    polarCxxPlacedWallSqrtFloorsExact output ∧
    polarCxxContains output.lowerHeight lowerHeight ∧
    polarCxxContains output.lowerZ lowerZ ∧
    polarCxxContains output.upperHeight upperHeight ∧
    polarCxxContains output.upperX upperX := by
  have hframe := polarCxxEncloseLowPolarFrame_sound advance pitch vertical u p k
    hu hp hk hadvancePos hverticalPos hverticalOnePlusPos
  have haxis := polarCxxAxisXAtThree_sound
    (polarCxxEncloseLowPolarFrame advance pitch vertical) crossing u k crossingValue
    hu hk hcrossing hverticalPos
  have hframe0X : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.x
      (polarCxxRealLowPolarRows u p k).1.x := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.1
  have hframe0Y : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.y
      (polarCxxRealLowPolarRows u p k).1.y := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.2.1
  have hframe0Z : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.z
      (polarCxxRealLowPolarRows u p k).1.z := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.2.2.1
  have hframe1X : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.x
      (polarCxxRealLowPolarRows u p k).2.x := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.2.2.2.1
  have hframe1Y : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.y
      (polarCxxRealLowPolarRows u p k).2.y := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.2.2.2.2.1
  have hframe1Z : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.z
      (polarCxxRealLowPolarRows u p k).2.z := by
    simpa [polarCxxRealLowPolarPlacementFrame] using hframe.2.2.2.2.2.1
  have hrow0X : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.x exactRow0.x := by
    rw [← hexactRow0.1] at hframe0X
    exact hframe0X
  have hrow0Y : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.y exactRow0.y := by
    rw [← hexactRow0.2.1] at hframe0Y
    exact hframe0Y
  have hrow0Z : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row0.z exactRow0.z := by
    rw [← hexactRow0.2.2] at hframe0Z
    exact hframe0Z
  have hrow1X : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.x exactRow1.x := by
    rw [← hexactRow1.1] at hframe1X
    exact hframe1X
  have hrow1Y : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.y exactRow1.y := by
    rw [← hexactRow1.2.1] at hframe1Y
    exact hframe1Y
  have hrow1Z : polarCxxContains
      (polarCxxEncloseLowPolarFrame advance pitch vertical).row1.z exactRow1.z := by
    rw [← hexactRow1.2.2] at hframe1Z
    exact hframe1Z
  exact polar_placed_wall_witness_pass_certificate
    (polarCxxEncloseLowPolarFrame advance pitch vertical).row0
    (polarCxxEncloseLowPolarFrame advance pitch vertical).row1
    exactRow0 exactRow1
    (polarCxxAxisXAtThree (polarCxxEncloseLowPolarFrame advance pitch vertical) crossing)
    level ((2-crossingValue)*u/k) levelValue output lowerHeight lowerZ upperHeight upperX
    hrow0X hrow0Y hrow0Z hrow1X hrow1Y hrow1Z
    haxis hlevel hlowerStart hlowerZStart hupperStart hupperXStart
    hcontact0 hcontact1 hpass

theorem polar_bounds_square_endpoints_order {lo hi : ℤ} (hordered : lo ≤ hi) :
    polarBoundsSquareLower lo hi ≤ polarBoundsSquareUpper lo hi := by
  have hinput : (lo : ℝ)/1000000 ≤ (hi : ℝ)/1000000 := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hordered)
      (by norm_num : (0 : ℝ) ≤ 1000000)
  have hsound := polar_bounds_square_sound hordered le_rfl hinput
  have hscaled : (polarBoundsSquareLower lo hi : ℝ)/1000000 ≤
      (polarBoundsSquareUpper lo hi : ℝ)/1000000 := hsound.1.trans hsound.2
  have hreal : (polarBoundsSquareLower lo hi : ℝ) ≤
      (polarBoundsSquareUpper lo hi : ℝ) := by
    field_simp at hscaled
    nlinarith [hscaled]
  exact_mod_cast hreal

theorem polar_bounds_sum_of_squares_order
    (aLo aHi bLo bHi : ℤ) (ha : aLo ≤ aHi) (hb : bLo ≤ bHi) :
    polarBoundsSquareLower aLo aHi + polarBoundsSquareLower bLo bHi ≤
      polarBoundsSquareUpper aLo aHi + polarBoundsSquareUpper bLo bHi := by
  have hA := polar_bounds_square_endpoints_order ha
  have hB := polar_bounds_square_endpoints_order hb
  omega

def polarBoundsTiltSqLower (uLo uHi pLo pHi : ℤ) : ℤ :=
  polarBoundsSquareLower uLo uHi + polarBoundsSquareLower pLo pHi

def polarBoundsTiltSqUpper (uLo uHi pLo pHi : ℤ) : ℤ :=
  polarBoundsSquareUpper uLo uHi + polarBoundsSquareUpper pLo pHi

def polarBoundsNextBandTiltLower (uLo uHi pLo pHi : ℤ) : ℤ :=
  max (polarBoundsTiltSqLower uLo uHi pLo pHi) 190000

def polarBoundsNextBandTiltUpper (uLo uHi pLo pHi : ℤ) : ℤ :=
  min (polarBoundsTiltSqUpper uLo uHi pLo pHi) 225600

def polarBoundsSqrtLower (lo : ℤ) : ℤ := polarCxxIntegerSqrt (lo*1000000)

def polarBoundsSqrtUpper (hi : ℤ) : ℤ := polarCxxIntegerSqrt (hi*1000000)+1

def polarCxxNextBandVerticalBounds (uLo uHi pLo pHi : ℤ) : PolarCxxInterval :=
  ⟨polarBoundsSqrtLower
      (1000000-polarBoundsNextBandTiltUpper uLo uHi pLo pHi),
    polarBoundsSqrtUpper
      (1000000-polarBoundsNextBandTiltLower uLo uHi pLo pHi)⟩

theorem polarCxxNextBandVerticalLower_positive
    (uLo uHi pLo pHi : ℤ)
    (huOrdered : uLo ≤ uHi) (hpOrdered : pLo ≤ pHi)
    (hintersectLo : 190000 ≤ polarBoundsTiltSqUpper uLo uHi pLo pHi)
    (hintersectHi : polarBoundsTiltSqLower uLo uHi pLo pHi ≤ 225600) :
    0 < (polarCxxNextBandVerticalBounds uLo uHi pLo pHi).lo := by
  let rawLo := polarBoundsTiltSqLower uLo uHi pLo pHi
  let rawHi := polarBoundsTiltSqUpper uLo uHi pLo pHi
  let tiltLo := polarBoundsNextBandTiltLower uLo uHi pLo pHi
  let tiltHi := polarBoundsNextBandTiltUpper uLo uHi pLo pHi
  have hrawOrdered : rawLo ≤ rawHi :=
    polar_bounds_sum_of_squares_order uLo uHi pLo pHi huOrdered hpOrdered
  have hlo : 190000 ≤ tiltLo := by
    dsimp [tiltLo,polarBoundsNextBandTiltLower,rawLo]
    exact le_max_right _ _
  have hhi : tiltHi ≤ 225600 := by
    dsimp [tiltHi,polarBoundsNextBandTiltUpper,rawHi]
    exact min_le_right _ _
  have htiltOrder : tiltLo ≤ tiltHi := by
    dsimp [tiltLo,tiltHi,polarBoundsNextBandTiltLower,polarBoundsNextBandTiltUpper]
    have hmaxRaw : max rawLo 190000 ≤ rawHi := max_le hrawOrdered hintersectLo
    have hmaxCap : max rawLo 190000 ≤ 225600 := max_le hintersectHi (by norm_num)
    exact le_min hmaxRaw hmaxCap
  have hradLo : 774400 ≤ 1000000-tiltHi := by omega
  have hradHi : 1000000-tiltHi ≤ 810000 := by omega
  have hradIntLo : 1 ≤ (1000000-tiltHi)*1000000 := by nlinarith
  have hradIntHi : (1000000-tiltHi)*1000000 ≤ 810000*1000000 := by nlinarith
  have hradSize : (1000000-tiltHi)*1000000 < (2:ℤ)^62 := by
    exact lt_of_le_of_lt hradIntHi (by norm_num)
  have hsqrt := polar_cxx_integer_sqrt_positive_of_scaled_root_range
    (1000000-tiltHi) hradIntLo hradSize
  simpa [polarCxxNextBandVerticalBounds,polarBoundsSqrtLower,tiltHi,
    polarBoundsNextBandTiltUpper,rawHi,polarBoundsTiltSqUpper] using hsqrt

/-- Soundness of the C++ lower/upper square-root endpoints. The upper input
must fit the 31-bit greedy loop's exact range. -/
theorem polar_bounds_sqrt_sound {lo hi : ℤ} {x : ℝ}
    (hlo0 : 0 ≤ lo) (hordered : lo ≤ hi)
    (hlo : (lo : ℝ)/1000000 ≤ x) (hhi : x ≤ (hi : ℝ)/1000000)
    (hupperRange : (hi*1000000).toNat < 2^62) :
    (polarBoundsSqrtLower lo : ℝ)/1000000 ≤ Real.sqrt x ∧
      Real.sqrt x ≤ (polarBoundsSqrtUpper hi : ℝ)/1000000 := by
  have hloRoot : 0 ≤ lo*1000000 := mul_nonneg hlo0 (by norm_num)
  have hhi0 : 0 ≤ hi := by omega
  have hhiRoot : 0 ≤ hi*1000000 := mul_nonneg hhi0 (by norm_num)
  have hrootLoInt := polar_cxx_integer_sqrt_square_le (lo*1000000) hloRoot
  have hrootLoReal : (polarCxxIntegerSqrt (lo*1000000) : ℝ)^2 ≤
      (lo : ℝ)*1000000 := by exact_mod_cast hrootLoInt
  have hrootLoFrac : ((polarBoundsSqrtLower lo : ℝ)/1000000)^2 ≤
      (lo : ℝ)/1000000 := by
    dsimp [polarBoundsSqrtLower]
    field_simp
    nlinarith [hrootLoReal]
  have hloReal : 0 ≤ (lo : ℝ)/1000000 := by positivity
  have hrootLoNonneg : 0 ≤ (polarBoundsSqrtLower lo : ℝ)/1000000 := by
    have hr : 0 ≤ polarCxxIntegerSqrt (lo*1000000) := by
      dsimp [polarCxxIntegerSqrt]
      exact Int.natCast_nonneg _
    dsimp [polarBoundsSqrtLower]
    positivity
  have hrootLower : (polarBoundsSqrtLower lo : ℝ)/1000000 ≤
      Real.sqrt ((lo : ℝ)/1000000) :=
    (Real.le_sqrt hrootLoNonneg hloReal).2 hrootLoFrac
  have hrootLoToX : (polarBoundsSqrtLower lo : ℝ)/1000000 ≤ Real.sqrt x :=
    hrootLower.trans (Real.sqrt_le_sqrt hlo)
  have hrootHiInt := polar_cxx_integer_sqrt_succ_square_gt
    (hi*1000000) hhiRoot hupperRange
  have hrootHiReal : (hi : ℝ)*1000000 <
      ((polarCxxIntegerSqrt (hi*1000000)+1 : ℤ) : ℝ)^2 := by
    exact_mod_cast hrootHiInt
  have hrootHiFrac : (hi : ℝ)/1000000 <
      ((polarBoundsSqrtUpper hi : ℝ)/1000000)^2 := by
    dsimp [polarBoundsSqrtUpper]
    field_simp
    nlinarith [hrootHiReal]
  have hhiReal : 0 ≤ (hi : ℝ)/1000000 := by positivity
  have hrootHiNonneg : 0 ≤ (polarBoundsSqrtUpper hi : ℝ)/1000000 := by
    have hr : 0 ≤ polarCxxIntegerSqrt (hi*1000000)+1 := by
      have hr0 : 0 ≤ polarCxxIntegerSqrt (hi*1000000) := by
        dsimp [polarCxxIntegerSqrt]
        exact Int.natCast_nonneg _
      linarith
    dsimp [polarBoundsSqrtUpper]
    positivity
  have hrootToHi : Real.sqrt ((hi : ℝ)/1000000) ≤
      (polarBoundsSqrtUpper hi : ℝ)/1000000 :=
    (Real.sqrt_le_iff).2 ⟨hrootHiNonneg, hrootHiFrac.le⟩
  have hrootToX : Real.sqrt x ≤ (polarBoundsSqrtUpper hi : ℝ)/1000000 :=
    (Real.sqrt_le_sqrt hhi).trans hrootToHi
  exact ⟨hrootLoToX,hrootToX⟩

/-- The vertical square-root enclosure used by `enclose_low_polar` is sound
throughout the full 22/25-to-9/10 inclination band. -/
theorem next_band_vertical_frame_sqrt_sound
    (tiltLo tiltHi : ℤ) (tilt : ℝ)
    (hlo : 190000 ≤ tiltLo) (hordered : tiltLo ≤ tiltHi)
    (hhi : tiltHi ≤ 225600)
    (htiltLo : (tiltLo : ℝ)/1000000 ≤ tilt)
    (htiltHi : tilt ≤ (tiltHi : ℝ)/1000000) :
    (polarBoundsSqrtLower (1000000-tiltHi) : ℝ)/1000000 ≤ Real.sqrt (1-tilt) ∧
      Real.sqrt (1-tilt) ≤
        (polarBoundsSqrtUpper (1000000-tiltLo) : ℝ)/1000000 := by
  have hradLo : 774400 ≤ 1000000-tiltHi := by omega
  have hradOrder : 1000000-tiltHi ≤ 1000000-tiltLo := by omega
  have hradHi : 1000000-tiltLo ≤ 810000 := by omega
  have hlo0 : 0 ≤ 1000000-tiltHi := by omega
  have hrootInputNonneg : 0 ≤ (1000000-tiltLo)*1000000 :=
    mul_nonneg (by omega) (by norm_num)
  have hrootInputBound : (1000000-tiltLo)*1000000 < (2 : ℤ)^62 := by
    calc
      (1000000-tiltLo)*1000000 ≤ 810000*1000000 :=
        mul_le_mul_of_nonneg_right hradHi (by norm_num)
      _ < (2 : ℤ)^62 := by norm_num
  have hrootInputCast :
      (((1000000-tiltLo)*1000000).toNat : ℤ) =
        (1000000-tiltLo)*1000000 := Int.toNat_of_nonneg hrootInputNonneg
  have hrootRangeInt :
      (((1000000-tiltLo)*1000000).toNat : ℤ) < (2 : ℤ)^62 := by
    rw [hrootInputCast]
    exact hrootInputBound
  have hrootRange : ((1000000-tiltLo)*1000000).toNat < 2^62 := by
    exact_mod_cast hrootRangeInt
  have htiltHiScaled : (1000000 : ℝ)*tilt ≤ (tiltHi : ℝ) := by
    have h := htiltHi
    field_simp at h
    linarith
  have htiltLoScaled : (tiltLo : ℝ) ≤ (1000000 : ℝ)*tilt := by
    have h := htiltLo
    field_simp at h
    linarith
  have hrealLo : ((1000000-tiltHi : ℤ) : ℝ)/1000000 ≤ 1-tilt := by
    rw [Int.cast_sub]
    field_simp
    ring_nf
    linarith [htiltHiScaled]
  have hrealHi : 1-tilt ≤ ((1000000-tiltLo : ℤ) : ℝ)/1000000 := by
    rw [Int.cast_sub]
    field_simp
    ring_nf
    linarith [htiltLoScaled]
  have hbound := polar_bounds_sqrt_sound (lo := 1000000-tiltHi)
    (hi := 1000000-tiltLo) hlo0 hradOrder hrealLo hrealHi hrootRange
  exact hbound

/-- Soundness of the actual `enclose_low_polar` vertical frame for a box of
advance/pitch coordinates whose squared-sum interval is clamped to the
next-polar band. -/
theorem polar_enclose_low_polar_vertical_sound
    (uLo uHi pLo pHi : ℤ) (u p k : ℝ)
    (huOrdered : uLo ≤ uHi) (hpOrdered : pLo ≤ pHi)
    (huLo : (uLo : ℝ)/1000000 ≤ u) (huHi : u ≤ (uHi : ℝ)/1000000)
    (hpLo : (pLo : ℝ)/1000000 ≤ p) (hpHi : p ≤ (pHi : ℝ)/1000000)
    (haxis : u^2+p^2+k^2=1)
    (hkLo : (22:ℝ)/25 ≤ k) (hkHi : k ≤ (9:ℝ)/10) :
    (polarBoundsSqrtLower (1000000-polarBoundsNextBandTiltUpper uLo uHi pLo pHi) : ℝ)/1000000 ≤ k ∧
      k ≤ (polarBoundsSqrtUpper (1000000-polarBoundsNextBandTiltLower uLo uHi pLo pHi) : ℝ)/1000000 := by
  let rawLo := polarBoundsTiltSqLower uLo uHi pLo pHi
  let rawHi := polarBoundsTiltSqUpper uLo uHi pLo pHi
  let tiltLo := polarBoundsNextBandTiltLower uLo uHi pLo pHi
  let tiltHi := polarBoundsNextBandTiltUpper uLo uHi pLo pHi
  let tilt : ℝ := u^2+p^2
  have huSquare := polar_bounds_square_sound huOrdered huLo huHi
  have hpSquare := polar_bounds_square_sound hpOrdered hpLo hpHi
  have hsum := polar_scaled_interval_add_sound
    (aLo := polarBoundsSquareLower uLo uHi)
    (aHi := polarBoundsSquareUpper uLo uHi)
    (bLo := polarBoundsSquareLower pLo pHi)
    (bHi := polarBoundsSquareUpper pLo pHi)
    (x := u^2) (y := p^2) huSquare.1 huSquare.2 hpSquare.1 hpSquare.2
  have hrawLo : (rawLo : ℝ)/1000000 ≤ tilt := by
    dsimp [rawLo,polarBoundsTiltSqLower,tilt]
    exact hsum.1
  have hrawHi : tilt ≤ (rawHi : ℝ)/1000000 := by
    dsimp [rawHi,polarBoundsTiltSqUpper,tilt]
    exact hsum.2
  have hrawOrdered : rawLo ≤ rawHi :=
    polar_bounds_sum_of_squares_order uLo uHi pLo pHi huOrdered hpOrdered
  have hkNonneg : 0 ≤ k := by linarith
  have hlowSq : ((22:ℝ)/25)^2 ≤ k^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkLo)
      (add_nonneg hkNonneg (by norm_num : 0 ≤ (22:ℝ)/25))]
  have hhighSq : k^2 ≤ ((9:ℝ)/10)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hkHi)
      (add_nonneg hkNonneg (by norm_num : 0 ≤ (9:ℝ)/10))]
  have htiltEq : tilt = 1-k^2 := by
    dsimp [tilt]
    nlinarith [haxis]
  have hbandLo : (190000:ℝ)/1000000 ≤ tilt := by
    have hconst : (190000:ℝ)/1000000 = 1-((9:ℝ)/10)^2 := by norm_num
    rw [hconst,htiltEq]
    nlinarith [hhighSq]
  have hbandHi : tilt ≤ (225600:ℝ)/1000000 := by
    have hconst : (225600:ℝ)/1000000 = 1-((22:ℝ)/25)^2 := by norm_num
    rw [hconst,htiltEq]
    nlinarith [hlowSq]
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hintersectsLoReal : (190000:ℝ)/1000000 ≤ (rawHi:ℝ)/1000000 :=
    hbandLo.trans hrawHi
  have hintersectsHiReal : (rawLo:ℝ)/1000000 ≤ (225600:ℝ)/1000000 :=
    hrawLo.trans hbandHi
  have hintersectsLo : 190000 ≤ rawHi := by
    have h := (div_le_div_iff_of_pos_right hscale).mp hintersectsLoReal
    exact_mod_cast h
  have hintersectsHi : rawLo ≤ 225600 := by
    have h := (div_le_div_iff_of_pos_right hscale).mp hintersectsHiReal
    exact_mod_cast h
  have hloBand : 190000 ≤ tiltLo := by
    dsimp [tiltLo,polarBoundsNextBandTiltLower]
    exact le_max_right _ _
  have hhiBand : tiltHi ≤ 225600 := by
    dsimp [tiltHi,polarBoundsNextBandTiltUpper]
    exact min_le_right _ _
  have hclampLoHi : tiltLo ≤ tiltHi := by
    dsimp [tiltLo,tiltHi,polarBoundsNextBandTiltLower,polarBoundsNextBandTiltUpper]
    have hmaxRaw : max rawLo 190000 ≤ rawHi := max_le hrawOrdered hintersectsLo
    have hmaxBand : max rawLo 190000 ≤ 225600 := max_le hintersectsHi (by norm_num)
    exact le_min hmaxRaw hmaxBand
  have hrawLoScaled : (rawLo:ℝ) ≤ tilt*1000000 :=
    (div_le_iff₀ hscale).mp hrawLo
  have hbandLoScaled : (190000:ℝ) ≤ tilt*1000000 :=
    (div_le_iff₀ hscale).mp hbandLo
  have htiltLoScaled : (tiltLo:ℝ)/1000000 ≤ tilt := by
    apply (div_le_iff₀ hscale).2
    dsimp [tiltLo,polarBoundsNextBandTiltLower]
    rw [Int.cast_max]
    exact max_le hrawLoScaled hbandLoScaled
  have hrawHiScaled : tilt*1000000 ≤ (rawHi:ℝ) :=
    (le_div_iff₀ hscale).mp hrawHi
  have hbandHiScaled : tilt*1000000 ≤ (225600:ℝ) :=
    (le_div_iff₀ hscale).mp hbandHi
  have htiltHiScaled : tilt ≤ (tiltHi:ℝ)/1000000 := by
    apply (le_div_iff₀ hscale).2
    dsimp [tiltHi,polarBoundsNextBandTiltUpper]
    rw [Int.cast_min]
    exact le_min hrawHiScaled hbandHiScaled
  have hvertical := next_band_vertical_frame_sqrt_sound tiltLo tiltHi tilt
    hloBand hclampLoHi hhiBand htiltLoScaled htiltHiScaled
  have hsqrtEq : Real.sqrt (1-tilt)=k := by
    have hrad : 1-tilt=k^2 := by linarith [htiltEq]
    rw [hrad]
    exact Real.sqrt_sq hkNonneg
  rw [hsqrtEq] at hvertical
  exact hvertical

/-- The source bounds from `enclose_low_polar` are outward for the concrete
next-band frame, including strictly positive advance/vertical denominators. -/
theorem polarCxxEncloseLowPolarNextBand_sound
    (uLo uHi pLo pHi : ℤ) (u p k : ℝ)
    (huOrdered : uLo ≤ uHi) (hpOrdered : pLo ≤ pHi)
    (huLo : (uLo : ℝ)/1000000 ≤ u) (huHi : u ≤ (uHi : ℝ)/1000000)
    (hpLo : (pLo : ℝ)/1000000 ≤ p) (hpHi : p ≤ (pHi : ℝ)/1000000)
    (haxis : u^2+p^2+k^2=1)
    (hkLo : (22:ℝ)/25 ≤ k) (hkHi : k ≤ (9:ℝ)/10)
    (hadvanceLo : 308000 ≤ uLo)
    (hintersectLo : 190000 ≤ polarBoundsTiltSqUpper uLo uHi pLo pHi)
    (hintersectHi : polarBoundsTiltSqLower uLo uHi pLo pHi ≤ 225600) :
    let vertical := polarCxxNextBandVerticalBounds uLo uHi pLo pHi
    let frame := polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩ vertical
    let exactFrame := polarCxxRealLowPolarPlacementFrame u p k
    polarCxxContains frame.row0.x exactFrame.row0.x ∧
    polarCxxContains frame.row0.y exactFrame.row0.y ∧
    polarCxxContains frame.row0.z exactFrame.row0.z ∧
    polarCxxContains frame.row1.x exactFrame.row1.x ∧
    polarCxxContains frame.row1.y exactFrame.row1.y ∧
    polarCxxContains frame.row1.z exactFrame.row1.z ∧
    polarCxxContains frame.crossing0 exactFrame.crossing0 ∧
    polarCxxContains frame.crossing1 exactFrame.crossing1 ∧
    polarCxxContains frame.level0 exactFrame.level0 ∧
    polarCxxContains frame.level1 exactFrame.level1 := by
  let vertical := polarCxxNextBandVerticalBounds uLo uHi pLo pHi
  let advance : PolarCxxInterval := ⟨uLo,uHi⟩
  let pitch : PolarCxxInterval := ⟨pLo,pHi⟩
  have hvertical := polar_enclose_low_polar_vertical_sound
    uLo uHi pLo pHi u p k huOrdered hpOrdered huLo huHi hpLo hpHi haxis hkLo hkHi
  have hverticalContains : polarCxxContains vertical k := by
    simpa [polarCxxContains,vertical,polarCxxNextBandVerticalBounds] using hvertical
  have hverticalPos : 0 < vertical.lo :=
    polarCxxNextBandVerticalLower_positive uLo uHi pLo pHi
      huOrdered hpOrdered hintersectLo hintersectHi
  have hadvancePos : 0 < advance.lo := by
    dsimp [advance]
    omega
  have hverticalOnePlusPos :
      0 < (polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo := by
    change 0 < 1000000+vertical.lo
    linarith [hverticalPos]
  simpa [advance,pitch,vertical,polarCxxEncloseLowPolarFrame,
    polarCxxRealLowPolarPlacementFrame] using
      polarCxxEncloseLowPolarFrame_sound advance pitch vertical u p k
        (by simpa [polarCxxContains,advance] using And.intro huLo huHi)
        (by simpa [polarCxxContains,pitch] using And.intro hpLo hpHi)
        hverticalContains hadvancePos hverticalPos hverticalOnePlusPos

/-- The C++ initial `all_placements` box contains the normalized translation
once the outer-wall support inequalities bound `tau(0)` and `zeta(0)`. -/
theorem polarCxxNextBandAllPlacements_contains
    (uLo uHi pLo pHi : ℤ) (u p k tau0 zeta0 : ℝ)
    (huOrdered : uLo ≤ uHi) (hpOrdered : pLo ≤ pHi)
    (huLo : (uLo : ℝ)/1000000 ≤ u) (huHi : u ≤ (uHi : ℝ)/1000000)
    (hpLo : (pLo : ℝ)/1000000 ≤ p) (hpHi : p ≤ (pHi : ℝ)/1000000)
    (haxis : u^2+p^2+k^2=1)
    (hkLo : (22:ℝ)/25 ≤ k) (hkHi : k ≤ (9:ℝ)/10)
    (hadvanceLo : 308000 ≤ uLo)
    (hintersectLo : 190000 ≤ polarBoundsTiltSqUpper uLo uHi pLo pHi)
    (hintersectHi : polarBoundsTiltSqLower uLo uHi pLo pHi ≤ 225600)
    (htauLo : 4-k/u-
      (|(polarCxxRealLowPolarPlacementFrame u p k).crossing0|+
        |(polarCxxRealLowPolarPlacementFrame u p k).crossing1|)/2 ≤ tau0)
    (htauHi : tau0 ≤
      (|(polarCxxRealLowPolarPlacementFrame u p k).crossing0|+
        |(polarCxxRealLowPolarPlacementFrame u p k).crossing1|)/2)
    (hzetaLo : 1-
      (|(polarCxxRealLowPolarPlacementFrame u p k).level0|+
        |(polarCxxRealLowPolarPlacementFrame u p k).level1|)/2-3*|p/k| ≤ zeta0)
    (hzetaHi : zeta0 ≤
      (|(polarCxxRealLowPolarPlacementFrame u p k).level0|+
        |(polarCxxRealLowPolarPlacementFrame u p k).level1|)/2+3*|p/k|) :
    polarCxxContains
      (polarCxxAllPlacements
        (polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩
          (polarCxxNextBandVerticalBounds uLo uHi pLo pHi))).crossing tau0 ∧
    polarCxxContains
      (polarCxxAllPlacements
        (polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩
          (polarCxxNextBandVerticalBounds uLo uHi pLo pHi))).level zeta0 := by
  let vertical := polarCxxNextBandVerticalBounds uLo uHi pLo pHi
  let advance : PolarCxxInterval := ⟨uLo,uHi⟩
  let pitch : PolarCxxInterval := ⟨pLo,pHi⟩
  let frame := polarCxxEncloseLowPolarFrame advance pitch vertical
  let exactFrame := polarCxxRealLowPolarPlacementFrame u p k
  have hframe := polarCxxEncloseLowPolarNextBand_sound
    uLo uHi pLo pHi u p k huOrdered hpOrdered huLo huHi hpLo hpHi haxis hkLo hkHi
    hadvanceLo hintersectLo hintersectHi
  rcases hframe with ⟨_,_,_,_,_,_,hCross0,hCross1,hLevel0,hLevel1⟩
  have hframe' :
      polarCxxContains frame.crossing0 exactFrame.crossing0 ∧
      polarCxxContains frame.crossing1 exactFrame.crossing1 ∧
      polarCxxContains frame.level0 exactFrame.level0 ∧
      polarCxxContains frame.level1 exactFrame.level1 := by
    simpa [frame,exactFrame,advance,pitch,vertical,
      polarCxxEncloseLowPolarFrame,polarCxxRealLowPolarPlacementFrame] using
      ⟨hCross0,hCross1,hLevel0,hLevel1⟩
  have hadvance : polarCxxContains frame.advance u := by
    simpa [frame,advance,polarCxxEncloseLowPolarFrame,polarCxxContains] using
      And.intro huLo huHi
  have hpitch : polarCxxContains frame.pitch p := by
    simpa [frame,pitch,polarCxxEncloseLowPolarFrame,polarCxxContains] using
      And.intro hpLo hpHi
  have hvertical : polarCxxContains frame.vertical k := by
    have hv := polar_enclose_low_polar_vertical_sound
      uLo uHi pLo pHi u p k huOrdered hpOrdered huLo huHi hpLo hpHi haxis hkLo hkHi
    simpa [frame,vertical,advance,pitch,polarCxxEncloseLowPolarFrame,
      polarCxxNextBandVerticalBounds,polarCxxContains] using hv
  have hAdvancePositive : 0 < frame.advance.lo := by
    change 0 < uLo
    omega
  have hVerticalPositive := polarCxxNextBandVerticalLower_positive
    uLo uHi pLo pHi huOrdered hpOrdered hintersectLo hintersectHi
  exact polarCxxAllPlacements_contains_supported_translation
    frame u k p exactFrame.crossing0 exactFrame.crossing1
    exactFrame.level0 exactFrame.level1 tau0 zeta0
    hadvance hvertical hpitch hframe'.1 hframe'.2.1 hframe'.2.2.1 hframe'.2.2.2
    hAdvancePositive (by simpa [frame,vertical,polarCxxEncloseLowPolarFrame] using hVerticalPositive)
    htauLo htauHi hzetaLo hzetaHi

/-- Placement-sphere certificate instantiated from the concrete clamped
next-band frame. `advance` and `pitch` are the effective boxes after the C++
pitch clipping step. -/
theorem polarCxxNextBandPlacedWitnessCertificate
    (uLo uHi pLo pHi : ℤ) (u p k : ℝ)
    (crossing level : PolarCxxInterval) (crossingValue levelValue : ℝ)
    (output : PolarCxxWitnessState)
    (lowerHeight lowerZ upperHeight upperX : ℝ)
    (lower0 upper0 lower1 upper1 : ℝ)
    (huOrdered : uLo ≤ uHi) (hpOrdered : pLo ≤ pHi)
    (huLo : (uLo : ℝ)/1000000 ≤ u) (huHi : u ≤ (uHi : ℝ)/1000000)
    (hpLo : (pLo : ℝ)/1000000 ≤ p) (hpHi : p ≤ (pHi : ℝ)/1000000)
    (haxis : u^2+p^2+k^2=1)
    (hkLo : (22:ℝ)/25 ≤ k) (hkHi : k ≤ (9:ℝ)/10)
    (hadvanceLo : 308000 ≤ uLo)
    (hintersectLo : 190000 ≤ polarBoundsTiltSqUpper uLo uHi pLo pHi)
    (hintersectHi : polarBoundsTiltSqLower uLo uHi pLo pHi ≤ 225600)
    (hcrossing : polarCxxContains crossing crossingValue)
    (hlevel : polarCxxContains level levelValue)
    (hlowerStart : -3 ≤ lowerHeight ∧ lowerHeight ≤ -2)
    (hlowerZStart : 0 ≤ lowerZ ∧ lowerZ ≤ 1)
    (hupperStart : 2 ≤ upperHeight ∧ upperHeight ≤ 3)
    (hupperXStart : 0 ≤ upperX ∧ upperX ≤ 1)
    (hcontact0 : PolarCxxExactWitnessContact
      (polarCxxExactWitnessRowsWithContacts (polarCxxRealLowPolarRows u p k)
        lower0 upper0 lower1 upper1).1
      ((2-crossingValue)*u/k) levelValue lowerHeight lowerZ upperHeight upperX)
    (hcontact1 : PolarCxxExactWitnessContact
      (polarCxxExactWitnessRowsWithContacts (polarCxxRealLowPolarRows u p k)
        lower0 upper0 lower1 upper1).2
      ((2-crossingValue)*u/k) levelValue lowerHeight lowerZ upperHeight upperX)
    (hpass : polarCxxPlacedWitnessPass
      (polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩
        (polarCxxNextBandVerticalBounds uLo uHi pLo pHi)).row0
      (polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩
        (polarCxxNextBandVerticalBounds uLo uHi pLo pHi)).row1
      (polarCxxAxisXAtThree
        (polarCxxEncloseLowPolarFrame ⟨uLo,uHi⟩ ⟨pLo,pHi⟩
          (polarCxxNextBandVerticalBounds uLo uHi pLo pHi)) crossing)
      level output) :
    polarCxxPlacedWallSqrtFloorsExact output ∧
    polarCxxContains output.lowerHeight lowerHeight ∧
    polarCxxContains output.lowerZ lowerZ ∧
    polarCxxContains output.upperHeight upperHeight ∧
    polarCxxContains output.upperX upperX := by
  have hadvancePos : 0 < uLo := by omega
  have hverticalPos := polarCxxNextBandVerticalLower_positive
    uLo uHi pLo pHi huOrdered hpOrdered hintersectLo hintersectHi
  let vertical := polarCxxNextBandVerticalBounds uLo uHi pLo pHi
  have hverticalContains : polarCxxContains vertical k := by
    have hvertical := polar_enclose_low_polar_vertical_sound
      uLo uHi pLo pHi u p k huOrdered hpOrdered huLo huHi hpLo hpHi haxis hkLo hkHi
    simpa [polarCxxContains,vertical,polarCxxNextBandVerticalBounds] using hvertical
  have hverticalOnePlusPos :
      0 < (polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo := by
    change 0 < 1000000+vertical.lo
    linarith [hverticalPos]
  let realRows := polarCxxRealLowPolarRows u p k
  let exactRows := polarCxxExactWitnessRowsWithContacts realRows lower0 upper0 lower1 upper1
  have hexact0 : exactRows.1.x=realRows.1.x ∧ exactRows.1.y=realRows.1.y ∧
      exactRows.1.z=realRows.1.z := by simp [exactRows,polarCxxExactWitnessRowsWithContacts]
  have hexact1 : exactRows.2.x=realRows.2.x ∧ exactRows.2.y=realRows.2.y ∧
      exactRows.2.z=realRows.2.z := by simp [exactRows,polarCxxExactWitnessRowsWithContacts]
  exact polarCxxEncloseLowPolarPlacedWitnessCertificate
    ⟨uLo,uHi⟩ ⟨pLo,pHi⟩ vertical u p k crossing level crossingValue levelValue
    exactRows.1 exactRows.2 output lowerHeight lowerZ upperHeight upperX
    (by simpa [polarCxxContains] using And.intro huLo huHi)
    (by simpa [polarCxxContains] using And.intro hpLo hpHi)
    hverticalContains hadvancePos hverticalPos hverticalOnePlusPos
    hcrossing hlevel hexact0 hexact1 hlowerStart hlowerZStart hupperStart hupperXStart
    hcontact0 hcontact1 hpass

/-- A tabulated integer square root and the positive C++ `down` rounding
produce a height half-width no greater than the true sphere-line half-width.
`root_bound` is the checked property of the integer square-root table entry. -/
theorem polar_sphere_table_half_lower
    (available bin root vertical half : ℤ)
    (havail : 0 ≤ available) (hroot : 0 ≤ root)
    (hvertical : 0 ≤ vertical) (hbin_available : bin*500 ≤ available)
    (hroot_bound : root^2 ≤ bin*500*1000000)
    (hhalf : half = polarCxxDown (vertical*root) 1000000) :
    (half : ℝ)/1000000 ≤
      (vertical : ℝ)/1000000 * Real.sqrt ((available : ℝ)/1000000) := by
  have hscaled : (1000000 : ℤ)*half ≤ vertical*root := by
    rw [hhalf]
    exact polar_cxx_down_lower (vertical*root) 1000000
      (mul_nonneg hvertical hroot) (by norm_num)
  have hscaledR : (1000000 : ℝ)*(half : ℝ) ≤ (vertical : ℝ)*(root : ℝ) :=
    by exact_mod_cast hscaled
  have hbinR : (bin : ℝ)*500 ≤ (available : ℝ) := by exact_mod_cast hbin_available
  have hrootR : (root : ℝ)^2 ≤ (bin : ℝ)*500*1000000 := by
    exact_mod_cast hroot_bound
  have hroot_available : (root : ℝ)^2 ≤ (available : ℝ)*1000000 := by
    nlinarith [hrootR, hbinR]
  have hrad_nonneg : 0 ≤ (available : ℝ)/1000000 := by positivity
  have hroot_fraction_nonneg : 0 ≤ (root : ℝ)/1000000 := by positivity
  have hroot_fraction_sq : ((root : ℝ)/1000000)^2 ≤ (available : ℝ)/1000000 := by
    field_simp
    nlinarith [hroot_available]
  have hroot_sqrt : (root : ℝ)/1000000 ≤ Real.sqrt ((available : ℝ)/1000000) := by
    by_contra hnot
    have hlt : Real.sqrt ((available : ℝ)/1000000) < (root : ℝ)/1000000 :=
      lt_of_not_ge hnot
    have hsum : 0 < (root : ℝ)/1000000 + Real.sqrt ((available : ℝ)/1000000) :=
      by linarith [Real.sqrt_nonneg ((available : ℝ)/1000000)]
    have hproduct : 0 <
        ((root : ℝ)/1000000 - Real.sqrt ((available : ℝ)/1000000)) *
        ((root : ℝ)/1000000 + Real.sqrt ((available : ℝ)/1000000)) :=
      mul_pos (sub_pos.mpr hlt) hsum
    have hsqrt : (Real.sqrt ((available : ℝ)/1000000))^2 =
        (available : ℝ)/1000000 := Real.sq_sqrt hrad_nonneg
    nlinarith [hroot_fraction_sq, hproduct, hsqrt]
  have hhalf_root : (half : ℝ)/1000000 ≤
      ((vertical : ℝ)/1000000)*((root : ℝ)/1000000) := by
    field_simp
    nlinarith [hscaledR]
  exact hhalf_root.trans (mul_le_mul_of_nonneg_left hroot_sqrt (by positivity))

theorem polar_sphere_table_half_lower_of_greedy
    (available : ℤ) (index : ℕ) (vertical half : ℤ)
    (havail : 0 ≤ available) (hindex : (index : ℤ)*500 ≤ available)
    (hvertical : 0 ≤ vertical)
    (hhalf : half = polarCxxDown
      (vertical*(polarGreedySqrt (index*500*1000000) : ℤ)) 1000000) :
    (half : ℝ)/1000000 ≤
      (vertical : ℝ)/1000000 * Real.sqrt ((available : ℝ)/1000000) := by
  have hroot_nat := polar_sphere_table_root_bound index
  have hroot_bound :
      ((polarGreedySqrt (index*500*1000000) : ℕ) : ℤ)^2 ≤
        (index : ℤ)*500*1000000 := by
    exact_mod_cast hroot_nat
  exact polar_sphere_table_half_lower available (index : ℤ)
    (polarGreedySqrt (index*500*1000000) : ℤ) vertical half havail
    (Int.natCast_nonneg (polarGreedySqrt (index*500*1000000))) hvertical hindex
    hroot_bound hhalf

theorem polar_sphere_table_half_lower_of_cxx_bin
    (available : ℕ) (vertical half : ℤ) (hvertical : 0 ≤ vertical)
    (hhalf : half = polarCxxDown
      (vertical*(polarGreedySqrt (polarCxxSphereBin available*500*1000000) : ℤ))
      1000000) :
    (half : ℝ)/1000000 ≤
      (vertical : ℝ)/1000000 * Real.sqrt ((available : ℝ)/1000000) := by
  have hindex : (polarCxxSphereBin available : ℤ)*500 ≤ (available : ℤ) := by
    exact_mod_cast polar_cxx_sphere_bin_step_le available
  exact polar_sphere_table_half_lower_of_greedy (available : ℤ)
    (polarCxxSphereBin available) vertical half (Int.natCast_nonneg _)
    hindex hvertical hhalf

theorem polar_sphere_table_half_lower_of_cxx_integer
    (available : ℤ) (vertical half : ℤ) (havail : 0 ≤ available)
    (hvertical : 0 ≤ vertical)
    (hhalf : half = polarCxxDown
      (vertical*(polarGreedySqrt (polarCxxSphereBinInt available*500*1000000) : ℤ))
      1000000) :
    (half : ℝ)/1000000 ≤
      (vertical : ℝ)/1000000 * Real.sqrt ((available : ℝ)/1000000) := by
  have hbin := polar_cxx_sphere_bin_matches_int available havail
  have hhalf_nat : half = polarCxxDown
      (vertical*(polarGreedySqrt (polarCxxSphereBin available.toNat*500*1000000) : ℤ))
      1000000 := by
    rw [← hbin]
    exact hhalf
  have hbound := polar_sphere_table_half_lower_of_cxx_bin available.toNat
    vertical half hvertical hhalf_nat
  have havailable_cast : (available.toNat : ℝ) = (available : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg havail
  rw [havailable_cast] at hbound
  exact hbound

/-- Adding the compulsory mass of the counted wings yields a smaller
upper bound for the same body's total volume. -/
theorem volume_from_counted_wings {v counted cap n core : ℝ} (hn : 0 ≤ n)
    (hmass : n*(v-core) ≤ counted) (hcap : v+counted ≤ cap) :
    v ≤ (cap+n*core)/(1+n) := by
  have hden : 0 < 1+n := by linarith
  apply (le_div_iff₀ hden).2
  nlinarith only [hmass, hcap]

/-! ### Ordered wall chord ranges

The following lemmas formalize the geometric-to-placement-range step used by
`polar_chord_box` in `one_slab_gap.cpp`. A lower-wall point and an upper-wall
point determine a chord `(X,Y,Z)` with `X,Z ∈ [0,1]` and `Y ≥ 4`. In the
polar transverse frame its two material-square coordinates lie in the
`sqrt 2` difference diamond. The sum of those coordinates gives the two
coordinate lower bounds and the chord-height upper bound used by the C++
placement strips. The separate interval-enclosure theorem below links the
real polar coefficients to the exact outward interval formulas in the source.
-/

theorem polar_ordered_wall_chord_projection_bounds
    (s gx gz X Y Z a b : ℝ)
    (hs : 0 < s) (hgx : 0 < gx) (hgz : 0 < gz)
    (hX1 : X ≤ 1) (hZ1 : Z ≤ 1)
    (hY : 4 ≤ Y)
    (hprojection : a+b = gx*X+gz*Z-s*Y)
    (hdiamond : |a|+|b| ≤ Real.sqrt 2) :
    4*s-Real.sqrt 2 ≤ gx*X+gz*Z ∧
      s*Y ≤ Real.sqrt 2+gx+gz := by
  have hsumLower : -Real.sqrt 2 ≤ a+b := by
    have ha : -|a| ≤ a := neg_abs_le a
    have hb : -|b| ≤ b := neg_abs_le b
    linarith
  have hlower : 4*s-Real.sqrt 2 ≤ gx*X+gz*Z := by
    rw [hprojection] at hsumLower
    nlinarith
  have hx : gx*X ≤ gx := by nlinarith
  have hz : gz*Z ≤ gz := by nlinarith
  constructor
  · exact hlower
  · rw [hprojection] at hsumLower
    nlinarith

/-- An ordered wall chord in a low-polar frame gives an algebraic upper
bound for the sum of its two lateral components. -/
theorem polar_ordered_chord_tilt_sum_bounds
    (u p k X Y Z a b : ℝ)
    (hs : 0<u+p) (hk : 0≤k) (hunit : u^2+k^2+p^2=1)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hX1 : X≤1) (hY : 4≤Y) (hZ1 : Z≤1)
    (hprojection : a+b =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y)
    (hdiamond : |a|+|b|≤Real.sqrt 2) :
    (u+p)^2+8*(u+p)≤4+2*Real.sqrt 2 ∧
      u+p≤Real.sqrt (20+2*Real.sqrt 2)-4 ∧ u+p<39/50 := by
  let s := u+p
  let gx := 1-u*(u+p)/(1+k)
  let gz := 1-p*(u+p)/(1+k)
  have hden : 0<1+k := by linarith
  have hk1 : k≤1 := by nlinarith [hunit]
  have hroot : Real.sqrt 2<99/70 := by
    have hsqrtSq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hupperSq : (2:ℝ)<(99/70)^2 := by norm_num
    nlinarith [hsqrtSq,hupperSq]
  have hprojected := polar_ordered_wall_chord_projection_bounds
    s gx gz X Y Z a b hs hgammaX hgammaZ
    hX1 hZ1 hY hprojection hdiamond
  have hgammaSum : gx+gz=2-s^2/(1+k) := by
    dsimp [gx,gz,s]
    field_simp [ne_of_gt hden]
    ring
  have hweightedUpper : gx*X+gz*Z≤gx+gz := by
    have hx : gx*X≤gx := by nlinarith [hgammaX,hX1]
    have hz : gz*Z≤gz := by nlinarith [hgammaZ,hZ1]
    linarith
  have hnecessary : 4*s-Real.sqrt 2≤2-s^2/(1+k) := by
    rw [← hgammaSum]
    exact hprojected.1.trans hweightedUpper
  have hratio : s^2/2≤s^2/(1+k) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg s,hk1]
  have hpoly : s^2+8*s≤4+2*Real.sqrt 2 := by
    nlinarith [hnecessary,hratio]
  have hshifted : (s+4)^2≤20+2*Real.sqrt 2 := by nlinarith [hpoly]
  have hradNonneg : 0≤20+2*Real.sqrt 2 := by positivity
  have hradSq : (Real.sqrt (20+2*Real.sqrt 2))^2=20+2*Real.sqrt 2 :=
    Real.sq_sqrt hradNonneg
  have hradUpper : Real.sqrt (20+2*Real.sqrt 2)<239/50 := by
    have hnumeric : 20+2*(99/70:ℝ)<(239/50)^2 := by norm_num
    have hrad : 20+2*Real.sqrt 2<(239/50)^2 := by nlinarith [hroot,hnumeric]
    nlinarith [hradSq,hrad,Real.sqrt_nonneg (20+2*Real.sqrt 2)]
  have hexact : s≤Real.sqrt (20+2*Real.sqrt 2)-4 := by
    have hsqle : (s+4)^2≤(Real.sqrt (20+2*Real.sqrt 2))^2 := by
      rw [hradSq]
      exact hshifted
    have hle : s+4≤Real.sqrt (20+2*Real.sqrt 2) :=
      le_of_sq_le_sq hsqle (Real.sqrt_nonneg (20+2*Real.sqrt 2))
    linarith
  have hrational : s<39/50 := by linarith [hexact,hradUpper]
  exact ⟨hpoly,hexact,hrational⟩

/-- A simple rational consequence of the sharp quadratic chord inequality. -/
theorem polar_ordered_chord_tilt_sum_lt_39_50
    (u p k X Y Z a b : ℝ)
    (hs : 0<u+p) (hk : 0≤k) (hunit : u^2+k^2+p^2=1)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hX1 : X≤1) (hY : 4≤Y) (hZ1 : Z≤1)
    (hprojection : a+b =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y)
    (hdiamond : |a|+|b|≤Real.sqrt 2) : u+p<39/50 := by
  exact (polar_ordered_chord_tilt_sum_bounds u p k X Y Z a b hs hk hunit
    hgammaX hgammaZ hX1 hY hZ1 hprojection hdiamond).2.2

/-- The unit-axis relation improves the rational cutoff without assuming an
external upper bound on the vertical component. -/
theorem polar_ordered_chord_tilt_sum_lt_773_1000
    (u p k X Y Z a b : ℝ)
    (hs : 0<u+p) (hk : 0≤k) (hunit : u^2+k^2+p^2=1)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hX1 : X≤1) (hY : 4≤Y) (hZ1 : Z≤1)
    (hprojection : a+b =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y)
    (hdiamond : |a|+|b|≤Real.sqrt 2) : u+p<773/1000 := by
  let s := u+p
  let gx := 1-u*(u+p)/(1+k)
  let gz := 1-p*(u+p)/(1+k)
  have hden : 0<1+k := by linarith
  have hroot : Real.sqrt 2<99/70 := by
    have hsqrtSq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hupperSq : (2:ℝ)<(99/70)^2 := by norm_num
    nlinarith [hsqrtSq,hupperSq]
  have hprojected := polar_ordered_wall_chord_projection_bounds
    s gx gz X Y Z a b hs hgammaX hgammaZ hX1 hZ1 hY hprojection hdiamond
  have hgammaSum : gx+gz=2-s^2/(1+k) := by
    dsimp [gx,gz,s]
    field_simp [ne_of_gt hden]
    ring
  have hweightedUpper : gx*X+gz*Z≤gx+gz := by
    have hx : gx*X≤gx := by nlinarith [hgammaX,hX1]
    have hz : gz*Z≤gz := by nlinarith [hgammaZ,hZ1]
    linarith
  have hnecessary : 4*s-Real.sqrt 2≤2-s^2/(1+k) := by
    rw [← hgammaSum]
    exact hprojected.1.trans hweightedUpper
  by_contra hcut
  have hcut' : (773/1000:ℝ)≤s := by linarith
  have hsumSq : s^2/2≤u^2+p^2 := by
    dsimp [s]
    nlinarith [sq_nonneg (u-p)]
  have hsquareLower : (773/1000:ℝ)^2≤s^2 := by nlinarith
  have hkSq : k^2≤1-(773/1000:ℝ)^2/2 := by
    dsimp [s] at hsumSq
    nlinarith [hunit,hsumSq,hcut']
  have hkUpper : k<838/1000 := by
    have hcmp : 1-(773/1000:ℝ)^2/2<(838/1000)^2 := by norm_num
    by_contra hkUpper
    have hkLower : (838/1000:ℝ)≤k := by linarith
    nlinarith
  have hdenUpper : 1+k≤1838/1000 := by linarith
  have hratio : (773/1000:ℝ)^2/(1838/1000)≤s^2/(1+k) := by
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<1838/1000) hden).2
    have hdenProduct := mul_le_mul_of_nonneg_left hdenUpper
      (sq_nonneg (773/1000:ℝ))
    have hnumProduct := mul_le_mul_of_nonneg_right hsquareLower
      (by norm_num : (0:ℝ)≤1838/1000)
    nlinarith
  have hseparation :
      2-(773/1000:ℝ)^2/(1838/1000)<4*(773/1000)-99/70 := by norm_num
  have hleft : 4*(773/1000:ℝ)-99/70≤4*s-Real.sqrt 2 := by
    linarith only [hcut',hroot]
  have hright : 2-s^2/(1+k)≤
      2-(773/1000:ℝ)^2/(1838/1000) := by linarith
  linarith

/-- Cauchy-Schwarz turns one positive weighted chord constraint into a lower
bound on the squared transverse separation. -/
theorem polar_weighted_chord_cauchy_square_bound
    (a b X Z R : ℝ)
    (hR : 0≤R)
    (hRle : R≤a*X+b*Z) :
    R^2≤(a^2+b^2)*(X^2+Z^2) := by
  have hweighted : (a*X+b*Z)^2≤(a^2+b^2)*(X^2+Z^2) := by
    nlinarith [sq_nonneg (a*Z-b*X)]
  nlinarith [hweighted,hRle,hR]

def polarCxxPolarChordCauchySquareLower
    (required xWeightHi zWeightHi : ℤ) : ℤ :=
  polarCxxDown ((max 0 required)^2*1000000)
    (xWeightHi^2+zWeightHi^2)

/-- Directed division for the Cauchy-Schwarz chord bound preserves a lower
enclosure of the actual transverse squared separation. All endpoint integers
are in millionths, matching `polar_chord_box`. -/
theorem polarCxxPolarChordCauchySquareLower_sound
    (required xWeightHi zWeightHi : ℤ) (gx gz X Z : ℝ)
    (hrequired : 0≤required)
    (hxHi : 0<xWeightHi) (hzHi : 0<zWeightHi)
    (hgx : 0≤gx) (hgz : 0≤gz)
    (hgxHi : gx≤(xWeightHi:ℝ)/1000000)
    (hgzHi : gz≤(zWeightHi:ℝ)/1000000)
    (hchord : (required:ℝ)/1000000≤gx*X+gz*Z) :
    (polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi : ℝ)/1000000
      ≤ X^2+Z^2 := by
  let denominator : ℤ := xWeightHi^2+zWeightHi^2
  have hdenInt : 0<denominator := by
    dsimp [denominator]
    have hx2 : 0<xWeightHi^2 := by positivity
    have hz2 : 0≤zWeightHi^2 := sq_nonneg _
    omega
  have hdenReal : (0:ℝ)<denominator := by exact_mod_cast hdenInt
  have hcoeff : gx^2+gz^2≤
      ((xWeightHi:ℝ)/1000000)^2+((zWeightHi:ℝ)/1000000)^2 := by
    have hx : gx^2≤((xWeightHi:ℝ)/1000000)^2 := by nlinarith [hgx,hgxHi]
    have hz : gz^2≤((zWeightHi:ℝ)/1000000)^2 := by nlinarith [hgz,hgzHi]
    linarith
  have hR : 0≤(required:ℝ)/1000000 := by positivity
  have hsquare := polar_weighted_chord_cauchy_square_bound
    gx gz X Z ((required:ℝ)/1000000) hR hchord
  have hscaledSquare :
      (required:ℝ)^2≤(denominator:ℝ)*(X^2+Z^2) := by
    have hdenEq :
        ((xWeightHi:ℝ)/1000000)^2+((zWeightHi:ℝ)/1000000)^2=
          (denominator:ℝ)/(1000000^2) := by
      dsimp [denominator]
      push_cast
      field_simp
    have hsqBound := calc
        ((required:ℝ)/1000000)^2≤(gx^2+gz^2)*(X^2+Z^2) := hsquare
        _ ≤ (((xWeightHi:ℝ)/1000000)^2+
             ((zWeightHi:ℝ)/1000000)^2)*(X^2+Z^2) :=
          mul_le_mul_of_nonneg_right hcoeff (add_nonneg (sq_nonneg X) (sq_nonneg Z))
        _ = ((denominator:ℝ)/(1000000^2))*(X^2+Z^2) := by rw [hdenEq]
    have hscaleSquared := mul_le_mul_of_nonneg_right hsqBound
      (sq_nonneg (1000000:ℝ))
    nlinarith
  have hscaledSquare' : (required:ℝ)^2≤(X^2+Z^2)*(denominator:ℝ) := by
    nlinarith [hscaledSquare]
  have hratio : (required:ℝ)^2/(denominator:ℝ)≤X^2+Z^2 :=
    (div_le_iff₀ hdenReal).2 hscaledSquare'
  have hround := polar_cxx_down_scaled_quotient_lower
    ((required^2)*1000000) denominator hdenInt
  have hrewrite : ((required^2*1000000:ℤ):ℝ)/
      ((denominator:ℝ)*1000000)=(required:ℝ)^2/(denominator:ℝ) := by
    push_cast
    field_simp [ne_of_gt hdenReal]
  have hfloor :
      (polarCxxDown (required^2*1000000) denominator:ℝ)/1000000≤X^2+Z^2 := by
    calc
      _ ≤ ((required^2*1000000:ℤ):ℝ)/((denominator:ℝ)*1000000) := hround
      _ = (required:ℝ)^2/(denominator:ℝ) := hrewrite
      _ ≤ X^2+Z^2 := hratio
  simpa [polarCxxPolarChordCauchySquareLower,denominator,max_eq_right hrequired] using hfloor

/-- On a feasible C++ chord box, the Cauchy floor is nonnegative and at most
two millionths-scaled units. This proves the wide quotient safely casts to
the source `Integer` type. -/
theorem polarCxxPolarChordCauchySquareLower_fits
    (required xWeightHi zWeightHi : ℤ)
    (hrequired : 0≤required)
    (hxHi : 0<xWeightHi) (hzHi : 0<zWeightHi)
    (hpossible : required≤xWeightHi+zWeightHi) :
    0≤polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi ∧
      polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi≤2000000 := by
  let denominator : ℤ := xWeightHi^2+zWeightHi^2
  let lower : ℤ := polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi
  have hden : 0<denominator := by
    dsimp [denominator]
    have hx2 : 0<xWeightHi^2 := by positivity
    have hz2 : 0≤zWeightHi^2 := sq_nonneg _
    omega
  have hdenReal : (0:ℝ)<denominator := by exact_mod_cast hden
  have hsumCast : (required:ℝ)≤(xWeightHi+zWeightHi:ℤ) := by exact_mod_cast hpossible
  push_cast at hsumCast
  have hreqSq : (required:ℝ)^2≤2*((xWeightHi:ℝ)^2+(zWeightHi:ℝ)^2) := by
    have hsum : 0≤(xWeightHi:ℝ)+(zWeightHi:ℝ) := by positivity
    have hrequiredReal : 0≤(required:ℝ) := by exact_mod_cast hrequired
    have hgap : 0≤(xWeightHi:ℝ)+(zWeightHi:ℝ)-(required:ℝ) := by linarith
    have hsumPlus : 0≤(xWeightHi:ℝ)+(zWeightHi:ℝ)+(required:ℝ) :=
      add_nonneg hsum hrequiredReal
    have hprod := mul_nonneg hgap hsumPlus
    have hsumSquare : ((xWeightHi:ℝ)+(zWeightHi:ℝ))^2≤
        2*((xWeightHi:ℝ)^2+(zWeightHi:ℝ)^2) := by
      nlinarith [sq_nonneg ((xWeightHi:ℝ)-(zWeightHi:ℝ))]
    nlinarith [hprod,hsumSquare]
  have hratio : (required:ℝ)^2/(denominator:ℝ)≤2 := by
    apply (div_le_iff₀ hdenReal).2
    dsimp [denominator]
    push_cast at hreqSq ⊢
    nlinarith [sq_nonneg ((xWeightHi:ℝ)-(zWeightHi:ℝ))]
  have hfloor := polar_cxx_down_scaled_quotient_lower
    (required^2*1000000) denominator hden
  have hrewrite : ((required^2*1000000:ℤ):ℝ)/
      ((denominator:ℝ)*1000000)=(required:ℝ)^2/(denominator:ℝ) := by
    push_cast
    field_simp [ne_of_gt hdenReal]
  have hlowerRatio : (lower:ℝ)/1000000≤2 := by
    have hround : (lower:ℝ)/1000000≤
        ((required^2*1000000:ℤ):ℝ)/((denominator:ℝ)*1000000) := by
      dsimp [lower,polarCxxPolarChordCauchySquareLower]
      rw [max_eq_right hrequired]
      exact hfloor
    calc
      (lower:ℝ)/1000000≤
          ((required^2*1000000:ℤ):ℝ)/((denominator:ℝ)*1000000) := hround
      _ = (required:ℝ)^2/(denominator:ℝ) := hrewrite
      _ ≤ 2 := hratio
  have hlowerNonneg : 0≤lower := by
    have hnumerator : 0≤required^2*1000000 := by positivity
    have hraw : 0≤polarCxxDown (required^2*1000000) denominator := by
      rw [polar_cxx_down_of_nonneg _ _ hnumerator (by omega)]
      exact Int.ediv_nonneg hnumerator (by omega)
    dsimp [lower,polarCxxPolarChordCauchySquareLower]
    rw [max_eq_right hrequired]
    exact hraw
  have hupper : (lower:ℝ)≤2000000 := by
    have h := (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).mp hlowerRatio
    nlinarith [h]
  have hupperInt : lower≤2000000 := by exact_mod_cast hupper
  exact ⟨hlowerNonneg,by omega⟩

theorem polarCxxPolarChordCoefficientSquare_fits
    (xWeightHi zWeightHi : ℤ)
    (hx : 0<xWeightHi) (hz : 0<zWeightHi)
    (hxhi : xWeightHi≤10000000) (hzhi : zWeightHi≤10000000) :
    0<xWeightHi^2+zWeightHi^2 ∧
      xWeightHi^2+zWeightHi^2<2^63 := by
  constructor
  · positivity
  · nlinarith [sq_nonneg (xWeightHi:ℝ),sq_nonneg (zWeightHi:ℝ)]

/-- If both positive coefficient endpoints pass the C++ ten-unit guard, the
feasible-chord check bounds the Cauchy numerator well within signed 128-bit
arithmetic. -/
theorem polarCxxPolarChordCauchyNumerator_fits_wide
    (positiveRequired : ℤ)
    (hlo : 0≤positiveRequired) (hhi : positiveRequired≤20000000) :
    positiveRequired^2*1000000<(2:ℤ)^126 := by
  have hleft : 0≤20000000-positiveRequired := by omega
  have hright : 0≤20000000+positiveRequired := by omega
  have hsq : positiveRequired^2≤20000000^2 := by
    nlinarith [mul_nonneg hleft hright]
  have hbound : positiveRequired^2*1000000≤20000000^2*1000000 := by
    nlinarith
  norm_num at hbound ⊢
  nlinarith

def polarCxxPolarChordStrengthenedSquareLower
    (required xWeightHi zWeightHi xMin zMin : ℤ) : ℤ :=
  max (xMin^2+zMin^2)
    (polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi*1000000)

def polarCxxPolarChordGain (squareLower yMax diameter : ℤ) : ℤ :=
  polarCxxDown (3*squareLower) (8*(yMax+diameter))

/-- The separate coordinate floors and the joint Cauchy chord bound both
lower-bound the same squared transverse displacement; taking their maximum
is still a sound lower enclosure. -/
theorem polarCxxPolarChordStrengthenedSquareLower_sound
    (required xWeightHi zWeightHi xMin zMin : ℤ) (gx gz X Z : ℝ)
    (hrequired : 0≤required)
    (hxWeightPos : 0<xWeightHi) (hzWeightPos : 0<zWeightHi)
    (hxMinPos : 0≤xMin) (hzMinPos : 0≤zMin)
    (hX : 0≤X) (hZ : 0≤Z) (hgx : 0≤gx) (hgz : 0≤gz)
    (hxmin : (xMin:ℝ)/1000000≤X) (hzmin : (zMin:ℝ)/1000000≤Z)
    (hgxHi : gx≤(xWeightHi:ℝ)/1000000)
    (hgzHi : gz≤(zWeightHi:ℝ)/1000000)
    (hchord : (required:ℝ)/1000000≤gx*X+gz*Z) :
    (polarCxxPolarChordStrengthenedSquareLower
      required xWeightHi zWeightHi xMin zMin : ℝ)/(1000000^2)≤X^2+Z^2 := by
  let cauchySq := polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hscaleSq : (0:ℝ)<1000000^2 := by positivity
  have hxScaled : (xMin:ℝ)≤X*1000000 :=
    (div_le_iff₀ hscale).1 hxmin
  have hzScaled : (zMin:ℝ)≤Z*1000000 :=
    (div_le_iff₀ hscale).1 hzmin
  have hxSq : (xMin:ℝ)^2≤X^2*(1000000:ℝ)^2 := by
    have hprod : 0≤(X*1000000-(xMin:ℝ))*(X*1000000+(xMin:ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [hprod]
  have hzSq : (zMin:ℝ)^2≤Z^2*(1000000:ℝ)^2 := by
    have hprod : 0≤(Z*1000000-(zMin:ℝ))*(Z*1000000+(zMin:ℝ)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [hprod]
  have hcoordinateScaled : ((xMin^2+zMin^2:ℤ):ℝ)≤
      (1000000:ℝ)^2*(X^2+Z^2) := by
    push_cast
    nlinarith [hxSq,hzSq]
  have hcauchy := polarCxxPolarChordCauchySquareLower_sound
    required xWeightHi zWeightHi gx gz X Z hrequired hxWeightPos hzWeightPos
    hgx hgz hgxHi hgzHi hchord
  have hscaleRatio : ((cauchySq*1000000:ℤ):ℝ)/(1000000^2)=
      (cauchySq:ℝ)/1000000 := by
    push_cast
    field_simp
  have hcauchyScaled : (cauchySq*1000000:ℝ)≤
      (1000000:ℝ)^2*(X^2+Z^2) := by
    have hratio : ((cauchySq*1000000:ℤ):ℝ)/(1000000^2)≤X^2+Z^2 := by
      rw [hscaleRatio]
      exact hcauchy
    have hscaled := (div_le_iff₀ hscaleSq).mp hratio
    simpa [mul_comm] using hscaled
  have hcauchyScaled' :
      ((polarCxxPolarChordCauchySquareLower required xWeightHi zWeightHi*1000000:ℤ):ℝ)≤
        (1000000:ℝ)^2*(X^2+Z^2) := by
    simpa [cauchySq,polarCxxPolarChordCauchySquareLower,max_eq_right hrequired] using hcauchyScaled
  have hmaxScaled :
      (polarCxxPolarChordStrengthenedSquareLower
        required xWeightHi zWeightHi xMin zMin : ℝ)≤
          (1000000:ℝ)^2*(X^2+Z^2) := by
    dsimp [polarCxxPolarChordStrengthenedSquareLower,cauchySq,
      polarCxxPolarChordCauchySquareLower]
    rw [Int.cast_max]
    exact max_le hcoordinateScaled hcauchyScaled'
  have hmaxScaled' :
      (polarCxxPolarChordStrengthenedSquareLower
        required xWeightHi zWeightHi xMin zMin : ℝ)≤
          (X^2+Z^2)*(1000000:ℝ)^2 := by simpa [mul_comm] using hmaxScaled
  exact (div_le_iff₀ hscaleSq).2 hmaxScaled'

/-- Directed rounding of the stronger missing-ball gain stays below the
geometric increment `3/8 * (X^2+Z^2)/(Y+distance)`. -/
theorem polarCxxPolarChordGain_sound
    (squareLower denominator : ℤ) (transverseSq gap : ℝ)
    (hsquare : (squareLower:ℝ)/(1000000^2)≤transverseSq)
    (htransverseSq : 0≤transverseSq)
    (hgap : 0<gap)
    (hdenominator : 8*gap≤(denominator:ℝ)/1000000) :
    (polarCxxDown (3*squareLower) denominator:ℝ)/1000000≤
      3*transverseSq/(8*gap) := by
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hscaleSq : (0:ℝ)<1000000^2 := by positivity
  have hdenPos : 0<denominator := by
    have hpos : (0:ℝ)<(denominator:ℝ)/1000000 := by linarith
    exact_mod_cast (by nlinarith : (0:ℝ)<denominator)
  have hdenScaled : (8*gap)*1000000≤denominator :=
    (le_div_iff₀ hscale).mp hdenominator
  have hsquareScaled : (squareLower:ℝ)≤transverseSq*(1000000:ℝ)^2 :=
    (div_le_iff₀ hscaleSq).mp hsquare
  have hfirst : 3*(squareLower:ℝ)*(8*gap)≤
      3*transverseSq*(1000000:ℝ)^2*(8*gap) := by
    have hmul : 3*(squareLower:ℝ)≤3*transverseSq*(1000000:ℝ)^2 := by
      calc
        3*(squareLower:ℝ)≤3*(transverseSq*(1000000:ℝ)^2) :=
          mul_le_mul_of_nonneg_left hsquareScaled (by norm_num : (0:ℝ)≤3)
        _ =3*transverseSq*(1000000:ℝ)^2 := by ring
    exact mul_le_mul_of_nonneg_right hmul (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hgap))
  have hsecond : 3*transverseSq*(1000000:ℝ)^2*(8*gap)≤
      3*transverseSq*((denominator:ℝ)*1000000) := by
    have hcoef : 0≤3*transverseSq*1000000 := by positivity
    calc
      3*transverseSq*(1000000:ℝ)^2*(8*gap)=
          (3*transverseSq*1000000)*(8*gap*1000000) := by ring
      _ ≤ (3*transverseSq*1000000)*(denominator:ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hdenScaled) hcoef
      _ = 3*transverseSq*((denominator:ℝ)*1000000) := by ring
  have hcross : 3*(squareLower:ℝ)*(8*gap)≤
      3*transverseSq*((denominator:ℝ)*1000000) := hfirst.trans hsecond
  have hquotient : ((3*squareLower:ℤ):ℝ)/
      ((denominator:ℝ)*1000000)≤3*transverseSq/(8*gap) := by
    apply (div_le_div_iff₀ (mul_pos (by exact_mod_cast hdenPos)
      (by norm_num : (0:ℝ)<1000000)) (mul_pos (by norm_num : (0:ℝ)<8) hgap)).2
    simpa [mul_assoc,mul_left_comm,mul_comm] using hcross
  have hround := polar_cxx_down_scaled_quotient_lower
    (3*squareLower) denominator hdenPos
  exact hround.trans hquotient

/-- Source-level gain enclosure: the strengthened squared-separation lower
bound and the outward `yMax`/diameter denominator imply the C++ radius gain
does not exceed the geometric `3/8` chord increment. -/
theorem polarCxxPolarChordGain_encloses_geometric_increment
    (squareLower yMax diameter : ℤ) (Y X Z : ℝ)
    (hsquare : (squareLower:ℝ)/(1000000^2)≤X^2+Z^2)
    (hY : 4≤Y) (hyMax : Y≤(yMax:ℝ)/1000000)
    (hdistance : Real.sqrt (Y^2+X^2+Z^2)≤(diameter:ℝ)/1000000) :
    (polarCxxPolarChordGain squareLower yMax diameter:ℝ)/1000000≤
      3*(X^2+Z^2)/(8*(Y+Real.sqrt (Y^2+X^2+Z^2))) := by
  let distance := Real.sqrt (Y^2+X^2+Z^2)
  let gap := Y+distance
  let denominator : ℤ := 8*(yMax+diameter)
  have hgap : 0<gap := by dsimp [gap,distance]; positivity
  have hgapUpper : gap≤((yMax+diameter:ℤ):ℝ)/1000000 := by
    dsimp [gap,distance]
    rw [Int.cast_add]
    linarith [hyMax,hdistance]
  have hdenominator : 8*gap≤(denominator:ℝ)/1000000 := by
    dsimp [denominator]
    push_cast
    nlinarith [hgapUpper]
  have htransverseSq : 0≤X^2+Z^2 := add_nonneg (sq_nonneg X) (sq_nonneg Z)
  have hgain := polarCxxPolarChordGain_sound squareLower denominator
    (X^2+Z^2) gap hsquare htransverseSq hgap hdenominator
  simpa [polarCxxPolarChordGain,denominator,gap,distance] using hgain

/-- In the next inclination band, the same ordered-chord inequality gives a
sharper tilt-sum cutoff because `k≤9/10`. -/
theorem polar_ordered_chord_next_band_sum_lt_31_40
    (u p k X Y Z a b : ℝ)
    (hs : 0<u+p) (hk : 0≤k) (hkHi : k≤9/10)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hX1 : X≤1) (hY : 4≤Y) (hZ1 : Z≤1)
    (hprojection : a+b =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y)
    (hdiamond : |a|+|b|≤Real.sqrt 2) :
    10*(u+p)^2+76*(u+p)≤38+19*Real.sqrt 2 ∧
      u+p≤(Real.sqrt (7296+760*Real.sqrt 2)-76)/20 ∧ u+p<31/40 := by
  let s := u+p
  let gx := 1-u*(u+p)/(1+k)
  let gz := 1-p*(u+p)/(1+k)
  have hden : 0<1+k := by linarith
  have hroot : Real.sqrt 2<99/70 := by
    have hsqrtSq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hupperSq : (2:ℝ)<(99/70)^2 := by norm_num
    nlinarith [hsqrtSq,hupperSq]
  have hprojected := polar_ordered_wall_chord_projection_bounds
    s gx gz X Y Z a b hs hgammaX hgammaZ hX1 hZ1 hY hprojection hdiamond
  have hgammaSum : gx+gz=2-s^2/(1+k) := by
    dsimp [gx,gz,s]
    field_simp [ne_of_gt hden]
    ring
  have hweightedUpper : gx*X+gz*Z≤gx+gz := by
    have hx : gx*X≤gx := by nlinarith [hgammaX,hX1]
    have hz : gz*Z≤gz := by nlinarith [hgammaZ,hZ1]
    linarith
  have hnecessary : 4*s-Real.sqrt 2≤2-s^2/(1+k) := by
    rw [← hgammaSum]
    exact hprojected.1.trans hweightedUpper
  have hdenHi : 1+k≤19/10 := by linarith
  have hratio : (10/19:ℝ)*s^2≤s^2/(1+k) := by
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg s,hdenHi]
  have hpoly : 10*s^2+76*s≤38+19*Real.sqrt 2 := by
    nlinarith [hnecessary,hratio]
  have hdisc : (20*s+76)^2≤7296+760*Real.sqrt 2 := by nlinarith [hpoly]
  have hradSq : (Real.sqrt (7296+760*Real.sqrt 2))^2=7296+760*Real.sqrt 2 :=
    Real.sq_sqrt (by positivity)
  have hdisc' : (20*s+76)^2≤(Real.sqrt (7296+760*Real.sqrt 2))^2 := by
    rw [hradSq]
    exact hdisc
  have hroot : 20*s+76≤Real.sqrt (7296+760*Real.sqrt 2) :=
    le_of_sq_le_sq hdisc' (Real.sqrt_nonneg _)
  have hexact : s≤(Real.sqrt (7296+760*Real.sqrt 2)-76)/20 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<20)).2
    linarith [hroot]
  have hrational : s<31/40 := by
    by_contra hnot
    have hsLower : 31/40≤s := le_of_not_gt hnot
    have hmonotone : 10*(31/40:ℝ)^2+76*(31/40)≤10*s^2+76*s := by
      have hleft : 0≤s-31/40 := by linarith
      have hright : 0≤10*(s+31/40)+76 := by linarith
      nlinarith [mul_nonneg hleft hright]
    have hnumeric : 38+19*(99/70:ℝ)<10*(31/40)^2+76*(31/40) := by norm_num
    nlinarith [hpoly,hmonotone,hroot,hnumeric]
  exact ⟨hpoly,hexact,hrational⟩

/-- In a unit transverse square, rotating the two coordinate differences by
45 degrees gives the `sqrt 2` difference diamond. -/
theorem polar_unit_square_diagonal_l1
    (c d a b : ℝ)
    (ha : a=(c+d)/Real.sqrt 2)
    (hb : b=(d-c)/Real.sqrt 2)
    (hc : |c|≤1) (hd : |d|≤1) :
    |a|+|b|≤Real.sqrt 2 := by
  have hcSq : c^2≤1 := by nlinarith [sq_abs c,abs_nonneg c]
  have hdSq : d^2≤1 := by nlinarith [sq_abs d,abs_nonneg d]
  have hcross : |c+d| * |d-c|=|d^2-c^2| := by
    calc
      |c+d| * |d-c| = |(c+d)*(d-c)| := by rw [abs_mul]
      _ = |d^2-c^2| := by congr 1; ring
  have hsumSq : (|c+d|+|d-c|)^2 =
      2*(c^2+d^2)+2*|d^2-c^2| := by
    have hfirst : |c+d|^2=(c+d)^2 := sq_abs _
    have hsecond : |d-c|^2=(d-c)^2 := sq_abs _
    nlinarith [hfirst,hsecond,hcross]
  have hsum : |c+d|+|d-c|≤2 := by
    have hsumNonneg : 0≤|c+d|+|d-c| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    by_cases hcd : c^2≤d^2
    · have habs : |d^2-c^2|=d^2-c^2 := abs_of_nonneg (sub_nonneg.mpr hcd)
      rw [habs] at hsumSq
      nlinarith [hsumSq,hdSq,hsumNonneg]
    · have hdc : d^2≤c^2 := le_of_not_ge hcd
      have habs : |d^2-c^2|=c^2-d^2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hdc)]
        ring
      rw [habs] at hsumSq
      nlinarith [hsumSq,hcSq,hsumNonneg]
  have hsqrtPos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  calc
    |a|+|b| = |(c+d)/Real.sqrt 2|+|(d-c)/Real.sqrt 2| := by rw [ha,hb]
    _ = (|c+d|+|d-c|)/Real.sqrt 2 := by
      rw [abs_div,abs_div,abs_of_pos hsqrtPos]
      ring
    _ ≤ 2/Real.sqrt 2 := div_le_div_of_nonneg_right hsum (le_of_lt hsqrtPos)
    _ = Real.sqrt 2 := by
      have hsquare : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
      field_simp [ne_of_gt hsqrtPos]
      nlinarith

/-- The `x` and `z` rows of the low-polar frame recover the canonical
transverse coordinates by the inverse 45-degree transform. -/
noncomputable def polarCxxPolarChordXX (u k : ℝ) : ℝ := 1-u^2/(1+k)

noncomputable def polarCxxPolarChordXZ (u p k : ℝ) : ℝ := (-u)*p/(1+k)

noncomputable def polarCxxPolarChordZZ (p k : ℝ) : ℝ := 1-p^2/(1+k)

noncomputable def polarCxxPolarChordProjectionCoordinates (u p k X Y Z : ℝ) : ℝ×ℝ :=
  (polarCxxPolarChordXX u k*X+polarCxxPolarChordXZ u p k*Z-u*Y,
    polarCxxPolarChordXZ u p k*X+polarCxxPolarChordZZ p k*Z-p*Y)

def polarCxxRowDot (row : PolarCxxRealRow) (X Y Z : ℝ) : ℝ :=
  row.x*X+row.y*Y+row.z*Z

def polarCxxRealRowCross (a b : PolarCxxRealRow) : PolarCxxRealRow :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def polarCxxRealRowLinearCombination
    (first second third : PolarCxxRealRow) (a b c : ℝ) : PolarCxxRealRow :=
  ⟨a*first.x+b*second.x+c*third.x,
    a*first.y+b*second.y+c*third.y,
    a*first.z+b*second.z+c*third.z⟩

/-- Orthogonality of the material frame transports unit-square bounds on
the first and third material coordinates to the corresponding row
projections of a world displacement. The displacement along the middle axis
is unrestricted. -/
theorem polarCxxOrthonormalTransverseBounds
    (first middle third : PolarCxxRealRow) (a b c : ℝ)
    (h00 : polarCxxRowDot first first.x first.y first.z=1)
    (h01 : polarCxxRowDot first middle.x middle.y middle.z=0)
    (h02 : polarCxxRowDot first third.x third.y third.z=0)
    (h20 : polarCxxRowDot third first.x first.y first.z=0)
    (h21 : polarCxxRowDot third middle.x middle.y middle.z=0)
    (h22 : polarCxxRowDot third third.x third.y third.z=1)
    (ha : |a|≤1) (hc : |c|≤1) :
    |polarCxxRowDot first
      (polarCxxRealRowLinearCombination first middle third a b c).x
      (polarCxxRealRowLinearCombination first middle third a b c).y
      (polarCxxRealRowLinearCombination first middle third a b c).z|≤1 ∧
    |polarCxxRowDot third
      (polarCxxRealRowLinearCombination first middle third a b c).x
      (polarCxxRealRowLinearCombination first middle third a b c).y
      (polarCxxRealRowLinearCombination first middle third a b c).z|≤1 := by
  have hfirst : polarCxxRowDot first
      (polarCxxRealRowLinearCombination first middle third a b c).x
      (polarCxxRealRowLinearCombination first middle third a b c).y
      (polarCxxRealRowLinearCombination first middle third a b c).z = a := by
    calc
      _ = a*polarCxxRowDot first first.x first.y first.z+
          b*polarCxxRowDot first middle.x middle.y middle.z+
          c*polarCxxRowDot first third.x third.y third.z := by
            simp [polarCxxRowDot,polarCxxRealRowLinearCombination]
            ring
      _ = a := by rw [h00,h01,h02]; ring
  have hthird : polarCxxRowDot third
      (polarCxxRealRowLinearCombination first middle third a b c).x
      (polarCxxRealRowLinearCombination first middle third a b c).y
      (polarCxxRealRowLinearCombination first middle third a b c).z = c := by
    calc
      _ = a*polarCxxRowDot third first.x first.y first.z+
          b*polarCxxRowDot third middle.x middle.y middle.z+
          c*polarCxxRowDot third third.x third.y third.z := by
            simp [polarCxxRowDot,polarCxxRealRowLinearCombination]
            ring
      _ = c := by rw [h20,h21,h22]; ring
  exact ⟨by rw [hfirst]; exact ha, by rw [hthird]; exact hc⟩

theorem polarCxxRealLowPolarRows_projected_coordinates
    (u p k X Y Z : ℝ) (hk : 0≤k) :
    let ab := polarCxxPolarChordProjectionCoordinates u p k X Y Z
    let rows := polarCxxRealLowPolarRows u p k
    ab.1+ab.2 =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y ∧
    polarCxxRowDot rows.1 X Y Z=(ab.1-ab.2)/Real.sqrt 2 ∧
    polarCxxRowDot rows.2 X Y Z=(ab.1+ab.2)/Real.sqrt 2 := by
  let ab := polarCxxPolarChordProjectionCoordinates u p k X Y Z
  let rows := polarCxxRealLowPolarRows u p k
  have hden : 1+k≠0 := ne_of_gt (by linarith)
  have hsqrt : Real.sqrt 2≠0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  constructor
  · dsimp [ab,polarCxxPolarChordProjectionCoordinates,
      polarCxxPolarChordXX,polarCxxPolarChordXZ,polarCxxPolarChordZZ]
    field_simp [hden]
    ring
  constructor
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot,
      ab,polarCxxPolarChordProjectionCoordinates,
      polarCxxPolarChordXX,polarCxxPolarChordXZ,polarCxxPolarChordZZ]
    field_simp [hden,hsqrt]
    ring
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot,
      ab,polarCxxPolarChordProjectionCoordinates,
      polarCxxPolarChordXX,polarCxxPolarChordXZ,polarCxxPolarChordZZ]
    field_simp [hden,hsqrt]
    ring

/-- For a unit polar axis `(u,k,p)`, the two source low-polar transverse rows
and that axis form an orthonormal material frame. -/
theorem polarCxxRealLowPolarRows_material_frame_orthonormal
    (u p k : ℝ) (hk : 0≤k) (hunit : u^2+k^2+p^2=1) :
    let rows := polarCxxRealLowPolarRows u p k
    let middle : PolarCxxRealRow := ⟨u,k,p⟩
    polarCxxRowDot rows.1 rows.1.x rows.1.y rows.1.z=1 ∧
    polarCxxRowDot rows.1 middle.x middle.y middle.z=0 ∧
    polarCxxRowDot rows.1 rows.2.x rows.2.y rows.2.z=0 ∧
    polarCxxRowDot rows.2 rows.1.x rows.1.y rows.1.z=0 ∧
    polarCxxRowDot rows.2 middle.x middle.y middle.z=0 ∧
    polarCxxRowDot rows.2 rows.2.x rows.2.y rows.2.z=1 := by
  let rows := polarCxxRealLowPolarRows u p k
  let middle : PolarCxxRealRow := ⟨u,k,p⟩
  have hden : 1+k≠0 := ne_of_gt (by linarith)
  have hsqrtPos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    rw [hsqrt]
    nlinarith [hunit]

  constructor
  · dsimp [rows,middle,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    linear_combination (p-u)*hunit
  constructor
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    rw [hsqrt]
    nlinarith [hunit]

  constructor
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    rw [hsqrt]
    nlinarith [hunit]
  constructor
  · dsimp [rows,middle,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    linear_combination -(u+p)*hunit
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRowDot]
    field_simp [hden,ne_of_gt hsqrtPos]
    rw [hsqrt]
    nlinarith [hunit]

/-- The low-polar orthonormal frame is positively oriented, so it is a proper
rotation frame and its material-coordinate linear combination is the actual
rigid-motion convention rather than a reflection. -/
theorem polarCxxRealLowPolarRows_right_handed
    (u p k : ℝ) (hk : 0≤k) (hunit : u^2+k^2+p^2=1) :
    let rows := polarCxxRealLowPolarRows u p k
    polarCxxRealRowCross rows.1 ⟨u,k,p⟩=rows.2 := by
  let rows := polarCxxRealLowPolarRows u p k
  have hden : 1+k≠0 := ne_of_gt (by linarith)
  have hsqrtPos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  ext
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRealRowCross]
    field_simp [hden,ne_of_gt hsqrtPos]
    nlinarith [hunit]
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRealRowCross]
    field_simp [hden,ne_of_gt hsqrtPos]
    ring
  · dsimp [rows,polarCxxRealLowPolarRows,polarCxxRealRowCross]
    field_simp [hden,ne_of_gt hsqrtPos]
    nlinarith [hunit]

/-- If a world displacement is the image of a material displacement under
the low-polar orthonormal frame, unit bounds on its first and third material
coordinates give the row-coordinate bounds used by the diamond lemma. -/
theorem polarCxxRealLowPolarRows_material_transverse_bounds
    (u p k dx dy dz : ℝ) (hk : 0≤k) (hunit : u^2+k^2+p^2=1)
    (hdx : |dx|≤1) (hdz : |dz|≤1) :
    let rows := polarCxxRealLowPolarRows u p k
    let middle : PolarCxxRealRow := ⟨u,k,p⟩
    |polarCxxRowDot rows.1
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).x
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).y
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).z|≤1 ∧
    |polarCxxRowDot rows.2
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).x
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).y
      (polarCxxRealRowLinearCombination rows.1 middle rows.2 dx dy dz).z|≤1 := by
  let rows := polarCxxRealLowPolarRows u p k
  let middle : PolarCxxRealRow := ⟨u,k,p⟩
  have horth := polarCxxRealLowPolarRows_material_frame_orthonormal u p k hk hunit
  exact polarCxxOrthonormalTransverseBounds rows.1 middle rows.2 dx dy dz
    horth.1 horth.2.1 horth.2.2.1 horth.2.2.2.1 horth.2.2.2.2.1 horth.2.2.2.2.2
    hdx hdz

def polarCxxPolarChordXMin (required zWeightHi xWeightHi : ℤ) : ℤ :=
  max 0 (polarCxxDown ((required-zWeightHi)*1000000) xWeightHi)

def polarCxxPolarChordZMin (required xWeightHi zWeightHi : ℤ) : ℤ :=
  max 0 (polarCxxDown ((required-xWeightHi)*1000000) zWeightHi)

def polarCxxPolarChordYMax (sumLo xWeightHi zWeightHi : ℤ) : ℤ :=
  min 6000000
    (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo)

def polarCxxPolarChordDiameter (yMax : ℤ) : ℤ :=
  polarCxxIntegerSqrt (yMax^2+2*1000000^2)+1

def polarCxxPolarChordOne : PolarCxxInterval := ⟨1000000,1000000⟩

def polarCxxPolarChordTiltSum (advance pitch : PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalAdd advance pitch

def polarCxxPolarChordXWeight (advance pitch vertical : PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalSub polarCxxPolarChordOne
    (polarCxxIntervalDiv
      (polarCxxIntervalMul advance (polarCxxPolarChordTiltSum advance pitch))
      (polarCxxIntervalAdd polarCxxPolarChordOne vertical))

def polarCxxPolarChordZWeight (advance pitch vertical : PolarCxxInterval) : PolarCxxInterval :=
  polarCxxIntervalSub polarCxxPolarChordOne
    (polarCxxIntervalDiv
      (polarCxxIntervalMul pitch (polarCxxPolarChordTiltSum advance pitch))
      (polarCxxIntervalAdd polarCxxPolarChordOne vertical))

def polarCxxPolarChordRequiredFromTiltSum (tiltSum : PolarCxxInterval) : ℤ :=
  polarCxxMulLower 4000000 4000000 tiltSum.lo tiltSum.hi-1414214

theorem polarCxxPolarChordRequired_exact
    (tiltSum : PolarCxxInterval) (hordered : tiltSum.lo ≤ tiltSum.hi)
    (hpositive : 0 < tiltSum.lo) :
    polarCxxPolarChordRequiredFromTiltSum tiltSum = 4*tiltSum.lo-1414214 := by
  have hproduct : 4000000*tiltSum.lo ≤ 4000000*tiltSum.hi := by
    nlinarith
  have hmin :
      min (min (4000000*tiltSum.lo) (4000000*tiltSum.hi))
        (min (4000000*tiltSum.lo) (4000000*tiltSum.hi)) =
          4000000*tiltSum.lo := by
    simp [min_eq_left hproduct]
  have hround : polarCxxDown (4000000*tiltSum.lo) 1000000 =
      (4000000*tiltSum.lo)/1000000 :=
    polar_cxx_down_of_nonneg _ _ (by positivity) (by norm_num)
  unfold polarCxxPolarChordRequiredFromTiltSum polarCxxMulLower
  rw [hmin,hround]
  omega

theorem polarCxxPolarChordFrameIntervals_contain_exact_weights
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (hu : polarCxxContains advance u) (hp : polarCxxContains pitch p)
    (hk : polarCxxContains vertical k) (hverticalLo : 0 ≤ vertical.lo) :
    polarCxxContains (polarCxxPolarChordTiltSum advance pitch) (u+p) ∧
      polarCxxContains (polarCxxPolarChordXWeight advance pitch vertical)
        (1-u*(u+p)/(1+k)) ∧
      polarCxxContains (polarCxxPolarChordZWeight advance pitch vertical)
        (1-p*(u+p)/(1+k)) := by
  have hone : polarCxxContains polarCxxPolarChordOne 1 := by
    norm_num [polarCxxContains,polarCxxPolarChordOne]
  have hsum := polarCxxIntervalAdd_sound advance pitch u p hu hp
  have hden := polarCxxIntervalAdd_sound polarCxxPolarChordOne vertical 1 k hone hk
  have hdenPos : 0 < (polarCxxIntervalAdd polarCxxPolarChordOne vertical).lo := by
    simp [polarCxxIntervalAdd,polarCxxPolarChordOne]
    omega
  have hxProduct := polarCxxIntervalMul_sound advance
    (polarCxxPolarChordTiltSum advance pitch) u (u+p) hu hsum
  have hzProduct := polarCxxIntervalMul_sound pitch
    (polarCxxPolarChordTiltSum advance pitch) p (u+p) hp hsum
  have hxQuotient := polarCxxIntervalDiv_sound
    (polarCxxIntervalMul advance (polarCxxPolarChordTiltSum advance pitch))
    (polarCxxIntervalAdd polarCxxPolarChordOne vertical)
    (u*(u+p)) (1+k) hxProduct hden hdenPos
  have hzQuotient := polarCxxIntervalDiv_sound
    (polarCxxIntervalMul pitch (polarCxxPolarChordTiltSum advance pitch))
    (polarCxxIntervalAdd polarCxxPolarChordOne vertical)
    (p*(u+p)) (1+k) hzProduct hden hdenPos
  have hxWeight := polarCxxIntervalSub_sound polarCxxPolarChordOne
    (polarCxxIntervalDiv
      (polarCxxIntervalMul advance (polarCxxPolarChordTiltSum advance pitch))
      (polarCxxIntervalAdd polarCxxPolarChordOne vertical))
    1 (u*(u+p)/(1+k)) hone hxQuotient
  have hzWeight := polarCxxIntervalSub_sound polarCxxPolarChordOne
    (polarCxxIntervalDiv
      (polarCxxIntervalMul pitch (polarCxxPolarChordTiltSum advance pitch))
      (polarCxxIntervalAdd polarCxxPolarChordOne vertical))
    1 (p*(u+p)/(1+k)) hone hzQuotient
  refine ⟨?_, ?_, ?_⟩
  · simpa [polarCxxPolarChordTiltSum] using hsum
  · simpa [polarCxxPolarChordXWeight,polarCxxPolarChordTiltSum] using hxWeight
  · simpa [polarCxxPolarChordZWeight,polarCxxPolarChordTiltSum] using hzWeight

structure PolarCxxPolarChordWallRanges where
  lowerYMin : ℤ
  lowerZMax : ℤ
  upperXMin : ℤ
  upperYMax : ℤ
  deriving DecidableEq, Repr

/-- The integer ranges returned by `polar_chord_box`, at scale one million.
The argument order follows its `WallRanges` aggregate initializer. -/
def polarCxxPolarChordWallRanges (required sumLo xWeightHi zWeightHi : ℤ) :
    PolarCxxPolarChordWallRanges :=
  let xMin := polarCxxPolarChordXMin required zWeightHi xWeightHi
  let zMin := polarCxxPolarChordZMin required xWeightHi zWeightHi
  let yMax := polarCxxPolarChordYMax sumLo xWeightHi zWeightHi
  ⟨max 0 (5000000-yMax),1000000-zMin,xMin,min 6000000 (1000000+yMax)⟩

theorem polar_sqrt_two_below_cxx_root_two_hi :
    Real.sqrt 2 ≤ (1414214 : ℝ)/1000000 := by
  apply (Real.sqrt_le_iff).2
  constructor <;> norm_num

theorem polarCxxPolarChordMin_lower_bound
    (numerator denominator : ℤ) (x : ℝ)
    (hden : 0 < denominator) (hx : 0 ≤ x)
    (hlinear : (numerator : ℝ)/1000000 ≤
      ((denominator : ℝ)/1000000)*x) :
    (max 0 (polarCxxDown (numerator*1000000) denominator) : ℝ)/1000000 ≤ x := by
  have hdenReal : (0:ℝ)<denominator := by exact_mod_cast hden
  have hscale : (0:ℝ)<1000000 := by norm_num
  have hratio : (numerator : ℝ)/(denominator : ℝ) ≤ x := by
    apply (div_le_iff₀ hdenReal).2
    nlinarith [hlinear]
  have hround := polar_cxx_down_scaled_quotient_lower
    (numerator*1000000) denominator hden
  have hrewrite : ((numerator*1000000 : ℤ) : ℝ)/
      ((denominator : ℝ)*1000000) =
        (numerator : ℝ)/(denominator : ℝ) := by
    push_cast
    field_simp [ne_of_gt hdenReal]
  have hrawDiv : (polarCxxDown (numerator*1000000) denominator : ℝ)/1000000 ≤ x := by
    calc
      (polarCxxDown (numerator*1000000) denominator : ℝ)/1000000
          ≤ (numerator*1000000 : ℤ)/((denominator : ℝ)*1000000) := hround
      _ = (numerator : ℝ)/(denominator : ℝ) := hrewrite
      _ ≤ x := hratio
  have hraw : (polarCxxDown (numerator*1000000) denominator : ℝ) ≤
      x*1000000 := (div_le_iff₀ hscale).1 hrawDiv
  have hmax : (max 0 (polarCxxDown (numerator*1000000) denominator) : ℝ)
      ≤ x*1000000 := by
    exact max_le (by positivity) hraw
  exact (div_le_iff₀ hscale).2 hmax

theorem polarCxxPolarChordYMax_upper_bound
    (sumLo xWeightHi zWeightHi : ℤ) (Y s : ℝ)
    (hsumLo : 0 < sumLo)
    (hsum : (sumLo : ℝ)/1000000 ≤ s)
    (hYnonneg : 0 ≤ Y) (hYhi : Y ≤ 6)
    (hheight : s*Y ≤
      (1414214 : ℝ)/1000000+
        (xWeightHi : ℝ)/1000000+(zWeightHi : ℝ)/1000000) :
    Y ≤ (polarCxxPolarChordYMax sumLo xWeightHi zWeightHi : ℝ)/1000000 := by
  have hsumLoReal : 0 < (sumLo : ℝ)/1000000 := by positivity
  have hquotient : Y ≤
      ((1414214+xWeightHi+zWeightHi : ℤ) : ℝ)/(sumLo : ℝ) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<sumLo)).2
    have hleft : Y*(sumLo : ℝ) ≤ s*Y*1000000 := by
      have hsumScaled : (sumLo : ℝ) ≤ s*1000000 := by
        exact (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).mp hsum
      calc
        Y*(sumLo:ℝ) = (sumLo:ℝ)*Y := by ring
        _ ≤ (s*1000000)*Y := mul_le_mul_of_nonneg_right hsumScaled hYnonneg
        _ = s*Y*1000000 := by ring
    have hheightScaled : s*Y*1000000 ≤
        (1414214+xWeightHi+zWeightHi : ℤ) := by
      have hsumCast :
          ((1414214+xWeightHi+zWeightHi : ℤ) : ℝ) =
            1414214+(xWeightHi:ℝ)+(zWeightHi:ℝ) := by
        push_cast
        ring
      rw [hsumCast]
      nlinarith [hheight]
    calc
      Y*(sumLo : ℝ) ≤ s*Y*1000000 := hleft
      _ ≤ (1414214+xWeightHi+zWeightHi : ℤ) := hheightScaled
  have hround := polar_cxx_up_scaled_quotient_upper
    ((1414214+xWeightHi+zWeightHi)*1000000) sumLo hsumLo
  have hrewrite : (((1414214+xWeightHi+zWeightHi)*1000000 : ℤ) : ℝ)/
      ((sumLo : ℝ)*1000000) =
        ((1414214+xWeightHi+zWeightHi : ℤ) : ℝ)/(sumLo : ℝ) := by
    push_cast
    have hne : (sumLo : ℝ) ≠ 0 := ne_of_gt (by positivity)
    field_simp [hne]
  have hceil : ((1414214+xWeightHi+zWeightHi : ℤ) : ℝ)/(sumLo : ℝ) ≤
      (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo : ℝ)/1000000 := by
    rw [← hrewrite]
    exact hround
  have hceilY : Y ≤
      (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo : ℝ)/1000000 :=
    hquotient.trans hceil
  have hminScaled : Y*1000000 ≤
      ((min 6000000
        (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo) : ℤ) : ℝ) := by
    rw [Int.cast_min]
    change Y*1000000 ≤ min (6000000:ℝ)
      (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo : ℝ)
    apply le_min
    · nlinarith [hYhi]
    · nlinarith [hceilY]
  change Y ≤ ((min 6000000
      (polarCxxUp ((1414214+xWeightHi+zWeightHi)*1000000) sumLo) : ℤ) : ℝ)/1000000
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000)).2
  exact hminScaled

/-- From one ordered wall chord and its polar difference-diamond bound,
every coordinate of the C++ `WallRanges` initializer encloses the actual
contact coordinate. `required`, `sumLo`, and the coefficient upper endpoints
are the scaled integers computed by `polar_chord_box`. -/
theorem polarCxxPolarChordWallRanges_contains_contacts
    (s gx gz X Y Z lowerY lowerZ upperX upperY a b : ℝ)
    (required sumLo xWeightHi zWeightHi : ℤ)
    (hs : 0 < s) (hgx : 0 < gx) (hgz : 0 < gz)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY : 4 ≤ Y) (hYhi : Y ≤ 6)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (hlowerY : 0 ≤ lowerY ∧ lowerY ≤ 1)
    (hupperY : 5 ≤ upperY ∧ upperY ≤ 6)
    (hXeq : X = upperX)
    (hYeq : Y = upperY-lowerY)
    (hZeq : Z = 1-lowerZ)
    (hprojection : a+b = gx*X+gz*Z-s*Y)
    (hdiamond : |a|+|b| ≤ Real.sqrt 2)
    (hsumLo : 0 < sumLo)
    (hsum : (sumLo : ℝ)/1000000 ≤ s)
    (hrequired : required = 4*sumLo-1414214)
    (hxWeight : gx ≤ (xWeightHi : ℝ)/1000000)
    (hzWeight : gz ≤ (zWeightHi : ℝ)/1000000) :
    (((max 0 (5000000-polarCxxPolarChordYMax sumLo xWeightHi zWeightHi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
      lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeightHi zWeightHi : ℤ) : ℝ)/1000000) ∧
      (((polarCxxPolarChordXMin required zWeightHi xWeightHi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
      upperY ≤ (((min 6000000
        (1000000+polarCxxPolarChordYMax sumLo xWeightHi zWeightHi) : ℤ) : ℝ)/1000000) := by
  let xMin := polarCxxPolarChordXMin required zWeightHi xWeightHi
  let zMin := polarCxxPolarChordZMin required xWeightHi zWeightHi
  let yMax := polarCxxPolarChordYMax sumLo xWeightHi zWeightHi
  have hroot := polar_sqrt_two_below_cxx_root_two_hi
  have hrequiredReal : (required : ℝ)/1000000 ≤ 4*s-Real.sqrt 2 := by
    rw [hrequired]
    norm_num
    linarith
  have hprojectionBounds := polar_ordered_wall_chord_projection_bounds
    s gx gz X Y Z a b hs hgx hgz hX1 hZ1 hY hprojection hdiamond
  have hmain : (required : ℝ)/1000000 ≤ gx*X+gz*Z :=
    hrequiredReal.trans hprojectionBounds.1
  have hxProduct : gz*Z ≤ (zWeightHi : ℝ)/1000000 := by
    calc
      gz*Z ≤ gz := by nlinarith
      _ ≤ (zWeightHi : ℝ)/1000000 := hzWeight
  have hzProduct : gx*X ≤ (xWeightHi : ℝ)/1000000 := by
    calc
      gx*X ≤ gx := by nlinarith
      _ ≤ (xWeightHi : ℝ)/1000000 := hxWeight
  have hxNumerator : ((required-zWeightHi : ℤ) : ℝ)/1000000 ≤ gx*X := by
    have hcast : (required : ℝ)/1000000 =
        ((required-zWeightHi : ℤ) : ℝ)/1000000+(zWeightHi : ℝ)/1000000 := by
      push_cast
      ring
    rw [hcast] at hmain
    linarith
  have hzNumerator : ((required-xWeightHi : ℤ) : ℝ)/1000000 ≤ gz*Z := by
    have hcast : (required : ℝ)/1000000 =
        ((required-xWeightHi : ℤ) : ℝ)/1000000+(xWeightHi : ℝ)/1000000 := by
      push_cast
      ring
    rw [hcast] at hmain
    linarith
  have hxDen : 0 < xWeightHi := by
    have hpos : (0:ℝ)<(xWeightHi:ℝ) := by nlinarith [hgx,hxWeight]
    exact_mod_cast hpos
  have hzDen : 0 < zWeightHi := by
    have hpos : (0:ℝ)<(zWeightHi:ℝ) := by nlinarith [hgz,hzWeight]
    exact_mod_cast hpos
  have hxMinBound : (xMin:ℝ)/1000000 ≤ X := by
    simpa [xMin,polarCxxPolarChordXMin,Int.cast_max] using
      (polarCxxPolarChordMin_lower_bound
        (required-zWeightHi) xWeightHi X hxDen hX0
        (hxNumerator.trans (mul_le_mul_of_nonneg_right hxWeight hX0)))
  have hzMinBound : (zMin:ℝ)/1000000 ≤ Z := by
    simpa [zMin,polarCxxPolarChordZMin,Int.cast_max] using
      (polarCxxPolarChordMin_lower_bound
        (required-xWeightHi) zWeightHi Z hzDen hZ0
        (hzNumerator.trans (mul_le_mul_of_nonneg_right hzWeight hZ0)))
  have hheight : s*Y ≤
      (1414214:ℝ)/1000000+(xWeightHi:ℝ)/1000000+(zWeightHi:ℝ)/1000000 := by
    have hx := hxWeight
    have hz := hzWeight
    have hr := hroot
    linarith [hprojectionBounds.2]
  have hyMaxBound : Y ≤ (yMax:ℝ)/1000000 := by
    simpa [yMax,polarCxxPolarChordYMax] using polarCxxPolarChordYMax_upper_bound
      sumLo xWeightHi zWeightHi Y s hsumLo hsum
      (by linarith [hY]) hYhi hheight
  have hsumY : lowerY+Y=upperY := by rw [hYeq]; ring
  have hlowerScaled : (max 0 (5000000-yMax):ℝ) ≤ lowerY*1000000 := by
    apply max_le
    · exact mul_nonneg hlowerY.1 (by norm_num)
    · have hupperYlo := hupperY.1
      nlinarith [hyMaxBound,hsumY]
  have hlowerOut :
      (((max 0 (5000000-yMax) : ℤ) : ℝ)/1000000 ≤ lowerY) := by
    rw [Int.cast_max]
    rw [Int.cast_sub]
    norm_num
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<1000000)).2 hlowerScaled
  have hlowerZOut : lowerZ ≤ ((1000000-zMin : ℤ) : ℝ)/1000000 := by
    rw [Int.cast_sub, Int.cast_ofNat]
    change lowerZ ≤ (1000000-(zMin:ℝ))/1000000
    have hzBound' := hzMinBound
    rw [hZeq] at hzBound'
    have hscaled : lowerZ*1000000 ≤ 1000000-zMin := by
      nlinarith
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<1000000)).2 hscaled


  have hupperXOut : (xMin:ℝ)/1000000 ≤ upperX := by
    rw [← hXeq]
    exact hxMinBound
  have hupperYScaled : upperY*1000000 ≤
      min (6000000:ℝ) (1000000+(yMax:ℝ)) := by
    apply le_min
    · linarith [hupperY.2]
    · linarith [hsumY,hlowerY.2,hyMaxBound]
  have hupperYOut :
      upperY ≤ ((min (6000000:ℤ) (1000000+yMax) : ℤ) : ℝ)/1000000 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000)).2
    rw [Int.cast_min, Int.cast_add, Int.cast_ofNat]
    change upperY*1000000 ≤ min (6000000:ℝ) (1000000+(yMax:ℝ))
    exact hupperYScaled
  exact ⟨hlowerOut,hlowerZOut,hupperXOut,hupperYOut⟩

/-- C++ `diameter = isqrt(yMax^2+2)+1` encloses every chord length with
height at most `yMax` and both horizontal differences in `[0,1]`. -/
theorem polarCxxPolarChordDiameter_encloses_chord
    (yMax : ℤ) (Y X Z : ℝ)
    (hyMax0 : 0≤yMax) (hyMaxHi : yMax≤6000000)
    (hY0 : 0≤Y) (hYmax : Y≤(yMax:ℝ)/1000000)
    (hX0 : 0≤X) (hX1 : X≤1) (hZ0 : 0≤Z) (hZ1 : Z≤1) :
    Real.sqrt (Y^2+X^2+Z^2)≤
      (polarCxxPolarChordDiameter yMax:ℝ)/1000000 := by
  let radicand : ℤ := yMax^2+2*1000000^2
  let diameter : ℤ := polarCxxPolarChordDiameter yMax
  have hrad0 : 0≤radicand := by positivity
  have hradSize : radicand<(2:ℤ)^62 := by
    dsimp [radicand]
    nlinarith [hyMax0,hyMaxHi]
  have hfloor := polar_cxx_integer_sqrt_floor_exact radicand hrad0 hradSize
  have hdiamRoot : radicand<diameter^2 := by
    simpa [diameter,polarCxxPolarChordDiameter,radicand] using hfloor.2
  have hradCast : (radicand:ℝ)<(diameter:ℝ)^2 := by exact_mod_cast hdiamRoot
  have hscalePos : (0:ℝ)<1000000 := by norm_num
  have hscaleSqPos : (0:ℝ)<(1000000:ℝ)^2 := by positivity
  have hradReal : (radicand:ℝ)/(1000000:ℝ)^2=
      ((yMax:ℝ)/1000000)^2+2 := by
    dsimp [radicand]
    push_cast
    field_simp
    ring
  have hdiamReal : (diameter:ℝ)^2/(1000000:ℝ)^2=
      ((diameter:ℝ)/1000000)^2 := by
    field_simp
  have hscaledRoot : ((yMax:ℝ)/1000000)^2+2≤
      ((diameter:ℝ)/1000000)^2 := by
    have hdiv := div_lt_div_of_pos_right hradCast hscaleSqPos
    rw [hradReal,hdiamReal] at hdiv
    exact le_of_lt hdiv
  have hYsq : Y^2≤((yMax:ℝ)/1000000)^2 := by
    have hsumNonneg : 0≤(yMax:ℝ)/1000000+Y := by positivity
    have hdiffNonneg : 0≤(yMax:ℝ)/1000000-Y := by linarith [hYmax]
    nlinarith [mul_nonneg hsumNonneg hdiffNonneg]
  have hXsq : X^2≤1 := by nlinarith [hX0,hX1]
  have hZsq : Z^2≤1 := by nlinarith [hZ0,hZ1]
  have hsection : Y^2+X^2+Z^2≤((yMax:ℝ)/1000000)^2+2 := by linarith
  have hdiamNonneg : 0≤(diameter:ℝ)/1000000 := by
    dsimp [diameter,polarCxxPolarChordDiameter,polarCxxIntegerSqrt]
    positivity
  exact (Real.sqrt_le_iff).2 ⟨hdiamNonneg,hsection.trans hscaledRoot⟩

/-- Compose the coordinate/Cauchy square lower bound, the exact C++ diameter
enclosure, and the rounded gain formula for one ordered low-polar wall chord. -/
theorem polarCxxPolarChordStrengthenedGain_encloses_increment
    (required xWeightHi zWeightHi xMin zMin yMax : ℤ)
    (gx gz X Y Z : ℝ)
    (hrequired : 0≤required)
    (hxWeightPos : 0<xWeightHi) (hzWeightPos : 0<zWeightHi)
    (hxMinPos : 0≤xMin) (hzMinPos : 0≤zMin)
    (hX0 : 0≤X) (hX1 : X≤1) (hY : 4≤Y) (hZ0 : 0≤Z) (hZ1 : Z≤1)
    (hgx : 0≤gx) (hgz : 0≤gz)
    (hxmin : (xMin:ℝ)/1000000≤X) (hzmin : (zMin:ℝ)/1000000≤Z)
    (hgxHi : gx≤(xWeightHi:ℝ)/1000000)
    (hgzHi : gz≤(zWeightHi:ℝ)/1000000)
    (hchord : (required:ℝ)/1000000≤gx*X+gz*Z)
    (hyMax0 : 0≤yMax) (hyMaxHi : yMax≤6000000)
    (hyMax : Y≤(yMax:ℝ)/1000000) :
    (polarCxxPolarChordGain
      (polarCxxPolarChordStrengthenedSquareLower
        required xWeightHi zWeightHi xMin zMin)
      yMax (polarCxxPolarChordDiameter yMax) : ℝ)/1000000≤
      3*(X^2+Z^2)/(8*(Y+Real.sqrt (Y^2+X^2+Z^2))) := by
  have hsquare := polarCxxPolarChordStrengthenedSquareLower_sound
    required xWeightHi zWeightHi xMin zMin gx gz X Z hrequired
    hxWeightPos hzWeightPos hxMinPos hzMinPos hX0 hZ0 hgx hgz
    hxmin hzmin hgxHi hgzHi hchord
  have hdiam := polarCxxPolarChordDiameter_encloses_chord
    yMax Y X Z hyMax0 hyMaxHi (by linarith [hY]) hyMax hX0 hX1 hZ0 hZ1
  exact polarCxxPolarChordGain_encloses_geometric_increment
    (polarCxxPolarChordStrengthenedSquareLower
      required xWeightHi zWeightHi xMin zMin)
    yMax (polarCxxPolarChordDiameter yMax) Y X Z
    hsquare hY hyMax hdiam



/-- Compose the preceding range proof with the actual polar interval formulas
from `polar_chord_box`: its tilt-sum interval, its two coefficient intervals,
and the exact lower endpoint produced by multiplying by rational four. The
only geometric inputs are the ordered contacts and the transverse
difference-diamond inclusion. -/
theorem polarCxxPolarChordSourceRanges_contains_contacts
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (X Y Z lowerY lowerZ upperX upperY a b : ℝ)
    (hs : 0 < u+p) (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p) (hvertical : polarCxxContains vertical k)
    (hverticalLo : 0 ≤ vertical.lo) (hsumLo : 0 < (polarCxxPolarChordTiltSum advance pitch).lo)
    (hgx : 0 < 1-u*(u+p)/(1+k)) (hgz : 0 < 1-p*(u+p)/(1+k))
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY : 4 ≤ Y) (hYhi : Y ≤ 6)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1)
    (hlowerY : 0 ≤ lowerY ∧ lowerY ≤ 1)
    (hupperY : 5 ≤ upperY ∧ upperY ≤ 6)
    (hXeq : X = upperX) (hYeq : Y = upperY-lowerY)
    (hZeq : Z = 1-lowerZ)
    (hprojection : a+b =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y)
    (hdiamond : |a|+|b| ≤ Real.sqrt 2) :
    let tiltSum := polarCxxPolarChordTiltSum advance pitch
    let xWeight := polarCxxPolarChordXWeight advance pitch vertical
    let zWeight := polarCxxPolarChordZWeight advance pitch vertical
    let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
    required ≤ xWeight.hi+zWeight.hi ∧
      (((max 0 (5000000-polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
      lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeight.hi zWeight.hi : ℤ) : ℝ)/1000000) ∧
      (((polarCxxPolarChordXMin required zWeight.hi xWeight.hi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
      upperY ≤ (((min 6000000
        (1000000+polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000) := by
  let tiltSum := polarCxxPolarChordTiltSum advance pitch
  let xWeight := polarCxxPolarChordXWeight advance pitch vertical
  let zWeight := polarCxxPolarChordZWeight advance pitch vertical
  let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
  have hframe := polarCxxPolarChordFrameIntervals_contain_exact_weights
    advance pitch vertical u p k hadvance hpitch hvertical hverticalLo
  have hsumInterval : polarCxxContains tiltSum (u+p) := by
    simpa [tiltSum] using hframe.1
  have hxInterval : polarCxxContains xWeight (1-u*(u+p)/(1+k)) := by
    simpa [xWeight] using hframe.2.1
  have hzInterval : polarCxxContains zWeight (1-p*(u+p)/(1+k)) := by
    simpa [zWeight] using hframe.2.2
  have htiltOrdered : tiltSum.lo ≤ tiltSum.hi :=
    polarCxxContains_interval_valid tiltSum (u+p) hsumInterval
  have hrequired : required = 4*tiltSum.lo-1414214 := by
    exact polarCxxPolarChordRequired_exact tiltSum htiltOrdered hsumLo
  have hsum : (tiltSum.lo:ℝ)/1000000 ≤ u+p := hsumInterval.1
  have hxWeight : 1-u*(u+p)/(1+k) ≤ (xWeight.hi:ℝ)/1000000 := hxInterval.2
  have hzWeight : 1-p*(u+p)/(1+k) ≤ (zWeight.hi:ℝ)/1000000 := hzInterval.2
  have hrequiredReal : (required:ℝ)/1000000 ≤ 4*(u+p)-Real.sqrt 2 := by
    rw [hrequired]
    norm_num
    linarith [hsum,polar_sqrt_two_below_cxx_root_two_hi]
  have hprojectionBounds := polar_ordered_wall_chord_projection_bounds
    (u+p) (1-u*(u+p)/(1+k)) (1-p*(u+p)/(1+k)) X Y Z a b
    hs hgx hgz hX1 hZ1 hY hprojection hdiamond
  have hxProduct : (1-u*(u+p)/(1+k))*X ≤ (xWeight.hi:ℝ)/1000000 := by
    calc
      (1-u*(u+p)/(1+k))*X ≤ 1-u*(u+p)/(1+k) := by nlinarith [hX1,hgx]
      _ ≤ (xWeight.hi:ℝ)/1000000 := hxWeight
  have hzProduct : (1-p*(u+p)/(1+k))*Z ≤ (zWeight.hi:ℝ)/1000000 := by
    calc
      (1-p*(u+p)/(1+k))*Z ≤ 1-p*(u+p)/(1+k) := by nlinarith [hZ1,hgz]
      _ ≤ (zWeight.hi:ℝ)/1000000 := hzWeight
  have hpossibleReal : (required:ℝ) ≤ (xWeight.hi+zWeight.hi:ℤ) := by
    have hscaled : (required:ℝ)/1000000 ≤
        ((xWeight.hi+zWeight.hi:ℤ):ℝ)/1000000 := by
      calc
        (required:ℝ)/1000000 ≤ 4*(u+p)-Real.sqrt 2 :=
          hrequiredReal
        _ ≤ (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z :=
          hprojectionBounds.1
        _ ≤ (xWeight.hi:ℝ)/1000000+(zWeight.hi:ℝ)/1000000 :=
          add_le_add hxProduct hzProduct
        _ = ((xWeight.hi+zWeight.hi:ℤ):ℝ)/1000000 := by push_cast; ring
    have hscale := mul_le_mul_of_nonneg_right hscaled
      (by norm_num : (0:ℝ)≤1000000)
    norm_num at hscale ⊢
    nlinarith
  have hpossible : required ≤ xWeight.hi+zWeight.hi := by exact_mod_cast hpossibleReal
  have hresult := polarCxxPolarChordWallRanges_contains_contacts
    (u+p) (1-u*(u+p)/(1+k)) (1-p*(u+p)/(1+k)) X Y Z
    lowerY lowerZ upperX upperY a b required tiltSum.lo xWeight.hi zWeight.hi
    hs hgx hgz hX0 hX1 hY hYhi hZ0 hZ1 hlowerY hupperY hXeq hYeq hZeq
    hprojection hdiamond hsumLo hsum hrequired hxWeight hzWeight
  simpa [tiltSum,xWeight,zWeight,required] using And.intro hpossible hresult

/-- If the ordered chord has transverse material coordinates in the unit
square, the exact C++ low-polar row matrix supplies both scalar hypotheses
needed by the wall-range proof. Here `row0` and `row2` are the two transverse
material coordinate functionals applied to the world chord. -/
theorem polarCxxPolarChordSourceRanges_from_transverse_square
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (X Y Z lowerY lowerZ upperX upperY : ℝ)
    (hs : 0<u+p) (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p) (hvertical : polarCxxContains vertical k)
    (hverticalLo : 0≤vertical.lo)
    (hsumLo : 0<(polarCxxPolarChordTiltSum advance pitch).lo)
    (hgx : 0<1-u*(u+p)/(1+k)) (hgz : 0<1-p*(u+p)/(1+k))
    (hX0 : 0≤X) (hX1 : X≤1)
    (hY : 4≤Y) (hYhi : Y≤6)
    (hZ0 : 0≤Z) (hZ1 : Z≤1)
    (hlowerY : 0≤lowerY ∧ lowerY≤1)
    (hupperY : 5≤upperY ∧ upperY≤6)
    (hXeq : X=upperX) (hYeq : Y=upperY-lowerY)
    (hZeq : Z=1-lowerZ)
    (hrow0 : |polarCxxRowDot (polarCxxRealLowPolarRows u p k).1 X Y Z|≤1)
    (hrow2 : |polarCxxRowDot (polarCxxRealLowPolarRows u p k).2 X Y Z|≤1) :
    let tiltSum := polarCxxPolarChordTiltSum advance pitch
    let xWeight := polarCxxPolarChordXWeight advance pitch vertical
    let zWeight := polarCxxPolarChordZWeight advance pitch vertical
    let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
    required ≤ xWeight.hi+zWeight.hi ∧
      (((max 0 (5000000-polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
      lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeight.hi zWeight.hi : ℤ) : ℝ)/1000000) ∧
      (((polarCxxPolarChordXMin required zWeight.hi xWeight.hi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
      upperY ≤ (((min 6000000
        (1000000+polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000) := by
  let ab := polarCxxPolarChordProjectionCoordinates u p k X Y Z
  let rows := polarCxxRealLowPolarRows u p k
  let c := polarCxxRowDot rows.1 X Y Z
  let d := polarCxxRowDot rows.2 X Y Z
  have hk : 0≤k := by
    have hlo : (vertical.lo:ℝ)≥0 := by exact_mod_cast hverticalLo
    linarith [hvertical.1]
  have hrows := polarCxxRealLowPolarRows_projected_coordinates u p k X Y Z hk
  have hc : c=(ab.1-ab.2)/Real.sqrt 2 := by
    dsimp [c,rows,ab]
    exact hrows.2.1
  have hd : d=(ab.1+ab.2)/Real.sqrt 2 := by
    dsimp [d,rows,ab]
    exact hrows.2.2
  have hsqrtPos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtSq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have ha : ab.1=(c+d)/Real.sqrt 2 := by
    rw [hc,hd]
    field_simp [ne_of_gt hsqrtPos]
    rw [hsqrtSq]
    ring
  have hb : ab.2=(d-c)/Real.sqrt 2 := by
    rw [hc,hd]
    field_simp [ne_of_gt hsqrtPos]
    rw [hsqrtSq]
    ring
  have hdiamond : |ab.1|+|ab.2|≤Real.sqrt 2 :=
    polar_unit_square_diagonal_l1 c d ab.1 ab.2 ha hb hrow0 hrow2
  have hprojection : ab.1+ab.2 =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y := hrows.1
  simpa [ab] using polarCxxPolarChordSourceRanges_contains_contacts
    advance pitch vertical u p k X Y Z lowerY lowerZ upperX upperY ab.1 ab.2
    hs hadvance hpitch hvertical hverticalLo hsumLo hgx hgz hX0 hX1 hY hYhi
    hZ0 hZ1 hlowerY hupperY hXeq hYeq hZeq hprojection hdiamond

noncomputable def polarCxxLowPolarMaterialDisplacement
    (u p k dx dy dz : ℝ) : PolarCxxRealRow :=
  polarCxxRealRowLinearCombination
    (polarCxxRealLowPolarRows u p k).1 ⟨u,k,p⟩
    (polarCxxRealLowPolarRows u p k).2 dx dy dz

/-- The source `WallRanges` are valid for a chord whose endpoint difference
in material coordinates has unit-bounded transverse components and whose
world displacement is given by the exact low-polar material frame. This
composes frame orthonormality, square-to-diamond, the C++ interval formulas,
and directed rounding. -/
theorem polarCxxPolarChordSourceRanges_from_material_displacement
    (advance pitch vertical : PolarCxxInterval) (u p k dx dy dz : ℝ)
    (X Y Z lowerY lowerZ upperX upperY : ℝ)
    (hs : 0<u+p) (hunit : u^2+k^2+p^2=1) (hk : 0≤k)
    (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p) (hvertical : polarCxxContains vertical k)
    (hverticalLo : 0≤vertical.lo)
    (hsumLo : 0<(polarCxxPolarChordTiltSum advance pitch).lo)
    (hgx : 0<1-u*(u+p)/(1+k)) (hgz : 0<1-p*(u+p)/(1+k))
    (hdx : |dx|≤1) (hdz : |dz|≤1)
    (hX0 : 0≤X) (hX1 : X≤1)
    (hY : 4≤Y) (hYhi : Y≤6)
    (hZ0 : 0≤Z) (hZ1 : Z≤1)
    (hlowerY : 0≤lowerY ∧ lowerY≤1)
    (hupperY : 5≤upperY ∧ upperY≤6)
    (hXeq : X=upperX) (hYeq : Y=upperY-lowerY)
    (hZeq : Z=1-lowerZ)
    (hworld : X=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).x ∧
      Y=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).y ∧
      Z=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).z) :
    let tiltSum := polarCxxPolarChordTiltSum advance pitch
    let xWeight := polarCxxPolarChordXWeight advance pitch vertical
    let zWeight := polarCxxPolarChordZWeight advance pitch vertical
    let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
    required ≤ xWeight.hi+zWeight.hi ∧
      (((max 0 (5000000-polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
      lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeight.hi zWeight.hi : ℤ) : ℝ)/1000000) ∧
      (((polarCxxPolarChordXMin required zWeight.hi xWeight.hi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
      upperY ≤ (((min 6000000
        (1000000+polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000) := by
  let rows := polarCxxRealLowPolarRows u p k
  let middle : PolarCxxRealRow := ⟨u,k,p⟩
  have htrans := polarCxxRealLowPolarRows_material_transverse_bounds
    u p k dx dy dz hk hunit hdx hdz
  have hrow0 : |polarCxxRowDot rows.1 X Y Z|≤1 := by
    rw [hworld.1,hworld.2.1,hworld.2.2]
    simpa [rows,middle,polarCxxLowPolarMaterialDisplacement] using htrans.1
  have hrow2 : |polarCxxRowDot rows.2 X Y Z|≤1 := by
    rw [hworld.1,hworld.2.1,hworld.2.2]
    simpa [rows,middle,polarCxxLowPolarMaterialDisplacement] using htrans.2
  exact polarCxxPolarChordSourceRanges_from_transverse_square
    advance pitch vertical u p k X Y Z lowerY lowerZ upperX upperY
    hs hadvance hpitch hvertical hverticalLo hsumLo hgx hgz hX0 hX1 hY hYhi
    hZ0 hZ1 hlowerY hupperY hXeq hYeq hZeq hrow0 hrow2

/-- Material points from the entrance unit square automatically satisfy the
two transverse difference bounds. This specializes the material-displacement
version of the `WallRanges` theorem to an entrance-normalized body. -/
theorem polarCxxPolarChordSourceRanges_from_entrance_square_points
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (xA xB yA yB zA zB : ℝ) (X Y Z lowerY lowerZ upperX upperY : ℝ)
    (hs : 0<u+p) (hunit : u^2+k^2+p^2=1) (hk : 0≤k)
    (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p) (hvertical : polarCxxContains vertical k)
    (hverticalLo : 0≤vertical.lo)
    (hsumLo : 0<(polarCxxPolarChordTiltSum advance pitch).lo)
    (hgx : 0<1-u*(u+p)/(1+k)) (hgz : 0<1-p*(u+p)/(1+k))
    (hxA : 0≤xA ∧ xA≤1) (hxB : 0≤xB ∧ xB≤1)
    (hzA : 0≤zA ∧ zA≤1) (hzB : 0≤zB ∧ zB≤1)
    (hX0 : 0≤X) (hX1 : X≤1)
    (hY : 4≤Y) (hYhi : Y≤6)
    (hZ0 : 0≤Z) (hZ1 : Z≤1)
    (hlowerY : 0≤lowerY ∧ lowerY≤1)
    (hupperY : 5≤upperY ∧ upperY≤6)
    (hXeq : X=upperX) (hYeq : Y=upperY-lowerY)
    (hZeq : Z=1-lowerZ)
    (hworld : X=(polarCxxLowPolarMaterialDisplacement u p k (xB-xA) (yB-yA) (zB-zA)).x ∧
      Y=(polarCxxLowPolarMaterialDisplacement u p k (xB-xA) (yB-yA) (zB-zA)).y ∧
      Z=(polarCxxLowPolarMaterialDisplacement u p k (xB-xA) (yB-yA) (zB-zA)).z) :
    let tiltSum := polarCxxPolarChordTiltSum advance pitch
    let xWeight := polarCxxPolarChordXWeight advance pitch vertical
    let zWeight := polarCxxPolarChordZWeight advance pitch vertical
    let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
    required ≤ xWeight.hi+zWeight.hi ∧
      (((max 0 (5000000-polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
      lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeight.hi zWeight.hi : ℤ) : ℝ)/1000000) ∧
      (((polarCxxPolarChordXMin required zWeight.hi xWeight.hi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
      upperY ≤ (((min 6000000
        (1000000+polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000) := by
  have hdx : |xB-xA|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [hxA.1,hxA.2,hxB.1,hxB.2]
  have hdz : |zB-zA|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [hzA.1,hzA.2,hzB.1,hzB.2]
  exact polarCxxPolarChordSourceRanges_from_material_displacement
    advance pitch vertical u p k (xB-xA) (yB-yA) (zB-zA)
    X Y Z lowerY lowerZ upperX upperY hs hunit hk hadvance hpitch hvertical
    hverticalLo hsumLo hgx hgz hdx hdz hX0 hX1 hY hYhi hZ0 hZ1 hlowerY
    hupperY hXeq hYeq hZeq hworld

/-- A chord between the ordered walls, expressed in the actual low-polar
material frame of an entrance-square body, obeys the exact quadratic bound
on its lateral tilt sum. -/
theorem polarCxxLowPolarMaterialChord_tilt_bounds
    (u p k dx dy dz X Y Z : ℝ)
    (hs : 0<u+p) (hk : 0≤k) (hunit : u^2+k^2+p^2=1)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hdx : |dx|≤1) (hdz : |dz|≤1)
    (hX1 : X≤1) (hY : 4≤Y) (hZ1 : Z≤1)
    (hworld : X=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).x ∧
      Y=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).y ∧
      Z=(polarCxxLowPolarMaterialDisplacement u p k dx dy dz).z) :
    u+p≤Real.sqrt (20+2*Real.sqrt 2)-4 ∧ u+p<39/50 ∧ u+p<773/1000 := by
  let ab := polarCxxPolarChordProjectionCoordinates u p k X Y Z
  let rows := polarCxxRealLowPolarRows u p k
  let c := polarCxxRowDot rows.1 X Y Z
  let d := polarCxxRowDot rows.2 X Y Z
  have htrans := polarCxxRealLowPolarRows_material_transverse_bounds
    u p k dx dy dz hk hunit hdx hdz
  have hrow0 : |polarCxxRowDot rows.1 X Y Z|≤1 := by
    rw [hworld.1,hworld.2.1,hworld.2.2]
    simpa [rows,polarCxxLowPolarMaterialDisplacement] using htrans.1
  have hrow2 : |polarCxxRowDot rows.2 X Y Z|≤1 := by
    rw [hworld.1,hworld.2.1,hworld.2.2]
    simpa [rows,polarCxxLowPolarMaterialDisplacement] using htrans.2
  have hk' : 0≤k := hk
  have hrows := polarCxxRealLowPolarRows_projected_coordinates u p k X Y Z hk'
  have hc : c=(ab.1-ab.2)/Real.sqrt 2 := by
    dsimp [c,rows,ab]
    exact hrows.2.1
  have hd : d=(ab.1+ab.2)/Real.sqrt 2 := by
    dsimp [d,rows,ab]
    exact hrows.2.2
  have hsqrtPos : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtSq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have ha : ab.1=(c+d)/Real.sqrt 2 := by
    rw [hc,hd]
    field_simp [ne_of_gt hsqrtPos]
    rw [hsqrtSq]
    ring
  have hb : ab.2=(d-c)/Real.sqrt 2 := by
    rw [hc,hd]
    field_simp [ne_of_gt hsqrtPos]
    rw [hsqrtSq]
    ring
  have hdiamond : |ab.1|+|ab.2|≤Real.sqrt 2 :=
    polar_unit_square_diagonal_l1 c d ab.1 ab.2 ha hb hrow0 hrow2
  have hprojection : ab.1+ab.2 =
      (1-u*(u+p)/(1+k))*X+(1-p*(u+p)/(1+k))*Z-(u+p)*Y := hrows.1
  have hbound := polar_ordered_chord_tilt_sum_bounds
    u p k X Y Z ab.1 ab.2 hs hk hunit hgammaX hgammaZ hX1 hY hZ1
    hprojection hdiamond
  have hsharp := polar_ordered_chord_tilt_sum_lt_773_1000
    u p k X Y Z ab.1 ab.2 hs hk hunit hgammaX hgammaZ hX1 hY hZ1
    hprojection hdiamond
  exact ⟨hbound.2.1,hbound.2.2,hsharp⟩

end OrourkeSofa
