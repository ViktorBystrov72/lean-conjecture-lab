import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace OrourkeSofa

/-- If the two wall allowances cover a continuous arc and its endpoints
use different allowances, some time satisfies both. -/
theorem wall_overlap_between {lo hi wallA wallB : ℝ} {A B : ℝ → ℝ}
    (ht : lo ≤ hi)
    (hA : ContinuousOn A (Set.Icc lo hi)) (hB : ContinuousOn B (Set.Icc lo hi))
    (hcover : ∀ t ∈ Set.Icc lo hi, A t ≤ wallA ∨ B t ≤ wallB)
    (hstart : wallA < A lo) (hfinish : wallB < B hi) :
    ∃ t ∈ Set.Icc lo hi, A t ≤ wallA ∧ B t ≤ wallB := by
  have hleft : B lo ≤ wallB := (hcover lo (Set.left_mem_Icc.mpr ht)).resolve_left
    (not_le.mpr hstart)
  have hright : A hi ≤ wallA := (hcover hi (Set.right_mem_Icc.mpr ht)).resolve_right
    (not_le.mpr hfinish)
  have hzero : wallA-wallB ∈ Set.Icc (A hi - B hi) (A lo - B lo) := by
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, hmem, heq⟩ := intermediate_value_Icc' ht (hA.sub hB) hzero
  change A t - B t = wallA-wallB at heq
  rcases hcover t hmem with h | h
  · exact ⟨t, hmem, h, by linarith⟩
  · exact ⟨t, hmem, by linarith, h⟩

/-- The two wall allowances at positive projected yaw bound the projected
chord length by the weighted reciprocal-wall norm plus the perturbation. -/
theorem weighted_chord_walls (a b m wallA wallB G L X Y u v r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b)
    (hG : 0 ≤ G) (hGsq : G^2 = (m/a*wallA)^2 + (m/b*wallB)^2)
    (hL : 0 ≤ L) (hLsq : L^2 ≤ X^2 + Y^2) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hr : 0 ≤ r) (huv : u^2 + v^2 ≤ r^2)
    (hfirst : a*X-u ≤ wallA) (hsecond : b*Y+v ≤ wallB) :
    m*L ≤ G+r := by
  let xScale := m/a
  let yScale := m/b
  have hx0 : 0 ≤ xScale := by dsimp [xScale]; positivity
  have hy0 : 0 ≤ yScale := by dsimp [yScale]; positivity
  have hx1 : xScale ≤ 1 := (div_le_iff₀ ha).2 (by simpa using hma)
  have hy1 : yScale ≤ 1 := (div_le_iff₀ hb).2 (by simpa using hmb)
  let f := xScale*wallA
  let g := yScale*wallB
  let s := xScale*u
  let t := yScale*(-v)
  have hx : m*X ≤ f+s := by
    have h := mul_le_mul_of_nonneg_left hfirst hx0
    have heq : xScale*a = m := div_mul_cancel₀ m ha.ne'
    rw [mul_sub, ← mul_assoc, heq] at h
    dsimp [f, s]
    linarith
  have hy : m*Y ≤ g+t := by
    have h := mul_le_mul_of_nonneg_left hsecond hy0
    have heq : yScale*b = m := div_mul_cancel₀ m hb.ne'
    rw [mul_add, ← mul_assoc, heq] at h
    dsimp [g, t]
    linarith
  have hxsq := (sq_le_sq₀ (mul_nonneg hm.le hX) ((mul_nonneg hm.le hX).trans hx)).2 hx
  have hysq := (sq_le_sq₀ (mul_nonneg hm.le hY) ((mul_nonneg hm.le hY).trans hy)).2 hy
  have hst : s^2+t^2 ≤ r^2 := by
    have hfu := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hx0 (by norm_num)).2 hx1) (sq_nonneg u)
    have hgv := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hy0 (by norm_num)).2 hy1) (sq_nonneg v)
    dsimp [s, t]
    nlinarith only [hfu, hgv, huv]
  have hcross : f*s+g*t ≤ G*r := by
    by_contra! h
    have hd := (sq_lt_sq₀ (mul_nonneg hG hr) ((mul_nonneg hG hr).trans h.le)).2 h
    have he : (f*s+g*t)^2 ≤ G^2*r^2 := calc
      _ ≤ (f^2+g^2)*(s^2+t^2) := by nlinarith only [sq_nonneg (f*t-g*s)]
      _ = G^2*(s^2+t^2) := by rw [show G^2 = f^2+g^2 from hGsq]
      _ ≤ G^2*r^2 := mul_le_mul_of_nonneg_left hst (sq_nonneg G)
    nlinarith only [hd, he]
  have hproj := mul_le_mul_of_nonneg_left hLsq (sq_nonneg m)
  apply (sq_le_sq₀ (mul_nonneg hm.le hL) (add_nonneg hG hr)).1
  change G^2 = f^2+g^2 at hGsq
  nlinarith only [hxsq, hysq, hGsq, hst, hcross, hproj]

/-- An entire continuous arc cannot change wall allowances when every
horizontal projection along it is within the strict exclusion radius. -/
theorem wall_arc_obstruction {a b m wallA wallB G L r lo hi : ℝ}
    {X Y u v : ℝ → ℝ} (ht : lo ≤ hi)
    (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b)
    (hG : 0 ≤ G) (hGsq : G^2 = (m/a*wallA)^2 + (m/b*wallB)^2)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (hgap : G+r < m*L)
    (hA : ContinuousOn (fun t => a*X t-u t) (Set.Icc lo hi))
    (hB : ContinuousOn (fun t => b*Y t+v t) (Set.Icc lo hi))
    (hgeometry : ∀ t ∈ Set.Icc lo hi, 0 ≤ X t ∧ 0 ≤ Y t ∧
        L^2 ≤ (X t)^2+(Y t)^2 ∧ (u t)^2+(v t)^2 ≤ r^2)
    (hcover : ∀ t ∈ Set.Icc lo hi, a*X t-u t ≤ wallA ∨ b*Y t+v t ≤ wallB)
    (hstart : wallA < a*X lo-u lo) (hfinish : wallB < b*Y hi+v hi) : False := by
  obtain ⟨t, ht', hwallA, hwallB⟩ := wall_overlap_between ht hA hB hcover hstart hfinish
  obtain ⟨hx, hy, hlength, hdisplacement⟩ := hgeometry t ht'
  have h := weighted_chord_walls a b m wallA wallB G L (X t) (Y t) (u t) (v t) r
    ha hb hm hma hmb hG hGsq hL hlength hx hy hr hdisplacement hwallA hwallB
  linarith

/-- Keeping the two scaled squared coordinates gives the sharper
linear coefficient in the squared displacement bound. -/
theorem weighted_chord_quadratic (f g u v E r : ℝ)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hE : 0 ≤ E) (hEsq : E^2 = f^4+g^4)
    (hr : 0 ≤ r) (huv : u^2+v^2 ≤ r^2) :
    f^2*(1+u)^2+g^2*(1-v)^2 ≤ f^2+g^2+2*E*r+r^2 := by
  have hcross : f^2*u-g^2*v ≤ E*r := by
    by_contra! h
    have hsq := (sq_lt_sq₀ (mul_nonneg hE hr) ((mul_nonneg hE hr).trans h.le)).2 h
    have hcap : (f^2*u-g^2*v)^2 ≤ E^2*r^2 := calc
      _ ≤ (f^4+g^4)*(u^2+v^2) := by nlinarith only [sq_nonneg (f^2*v+g^2*u)]
      _ = E^2*(u^2+v^2) := by rw [hEsq]
      _ ≤ E^2*r^2 := mul_le_mul_of_nonneg_left huv (sq_nonneg E)
    nlinarith only [hsq, hcap]
  have hx := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hf (by norm_num)).2 hf1) (sq_nonneg u)
  have hy := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hg (by norm_num)).2 hg1) (sq_nonneg v)
  nlinarith only [hx, hy, huv, hcross]

theorem wall_gain_ratio (gamma E G : ℝ) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hEsq : E^2 = 1+gamma^4) (hGsq : G^2 = 1+gamma^2) : G ≤ 6/5*E := by
  apply (sq_le_sq₀ hG (by positivity)).1
  have hp : 4*G^2 ≤ 5*E^2 := by
    nlinarith only [hEsq, hGsq, sq_nonneg (1-2*gamma^2), sq_nonneg (gamma^2)]
  nlinarith only [hp, sq_nonneg E]

/-- The outward rounded squared test on a base station spacing gives
strict containment in the larger ball at the actual station spacing. -/
theorem chord_thickness_from_rounded_row (x₀ x G E Eupper δ : ℝ)
    (hx₀ : 0 ≤ x₀) (hx : x₀ < x) (hE : 0 ≤ E) (hEu : E ≤ Eupper) (hδ : 0 ≤ δ)
    (hrow : G^2+2*Eupper*δ+δ^2 ≤ x₀^2) :
    δ < Real.sqrt (x^2-G^2+E^2)-E := by
  have hxsq := (sq_lt_sq₀ hx₀ (hx₀.trans hx.le)).2 hx
  have he := mul_le_mul_of_nonneg_right hEu hδ
  have h : δ+E < Real.sqrt (x^2-G^2+E^2) :=
    (Real.lt_sqrt (add_nonneg hδ hE)).2 (by nlinarith only [hxsq, hrow, he])
  linarith

/-- Completing the two squares gives a rational certificate for a
ball radius without finding the nearest point on the ellipse. -/
theorem ellipse_ball_dual_bound (g η u v r : ℝ)
    (hg : g ≤ 1) (hη : 1 < η) (hball : u^2+v^2 ≤ r^2) :
    (1+u)^2+g*(1+v)^2 ≤ 1+g+η*r^2+1/(η-1)+g^2/(η-g) := by
  have hx : 2*u-(η-1)*u^2 ≤ 1/(η-1) := by
    apply (le_div_iff₀ (by linarith : 0 < η-1)).2
    nlinarith only [sq_nonneg ((η-1)*u-1)]
  have hy : 2*g*v-(η-g)*v^2 ≤ g^2/(η-g) := by
    apply (le_div_iff₀ (by linarith : 0 < η-g)).2
    nlinarith only [sq_nonneg ((η-g)*v-g)]
  have hηball := mul_le_mul_of_nonneg_left hball (show 0 ≤ η by linarith)
  nlinarith only [hx, hy, hηball]

/-- The smaller weight determines the scaled reciprocal-wall norm. -/
theorem wall_switch_weights (m n C : ℝ) (hm : 0 < m) (hmn : m ≤ n)
    (hsum : m+n = 1) (hC : 0 ≤ C) (hCsq : C^2 = 1/m^2+1/n^2) :
    1 < C ∧ 1 < m*Real.sqrt (C^2-1) ∧ 1 < m*C ∧ (m ≤ 4/5*n ∨ 5/4 < m*C) := by
  have hn : 0 < n := hm.trans_le hmn
  have hn1 : n < 1 := by linarith
  have hfrac : m < m/n := (lt_div_iff₀ hn).2 (by nlinarith [mul_pos hm (sub_pos.mpr hn1)])
  have hfrac2 := (sq_lt_sq₀ hm.le (by positivity)).2 hfrac
  have hsq : (m*C)^2 = 1+(m/n)^2 := by
    have h := congrArg (fun x : ℝ => m^2*x) hCsq
    calc
      _ = m^2*C^2 := by ring
      _ = m^2*(1/m^2+1/n^2) := h
      _ = 1+(m/n)^2 := by field_simp
  have hdiff : 1 < m^2*(C^2-1) := by nlinarith only [hsq, hfrac2]
  have hC' : 1 < C := by
    by_contra! h
    have hx := (sq_le_sq₀ hC (by norm_num)).2 h
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m)
      (show C^2-1 ≤ 0 by linarith)
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ C^2-1 by nlinarith)
  have hfirst : 1 < m*Real.sqrt (C^2-1) := by
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).1
    rw [mul_pow, hs]
    linarith
  have hgain : 1 < m*C := by
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).1
    nlinarith only [hsq, hfrac2, sq_nonneg m]
  refine ⟨hC', hfirst, hgain, ?_⟩
  by_cases h : m ≤ 4/5*n
  · exact Or.inl h
  · right
    have hq : 4/5 < m/n := (lt_div_iff₀ hn).2 (lt_of_not_ge h)
    have hq2 := (sq_lt_sq₀ (by norm_num) (by positivity)).2 hq
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).1
    nlinarith only [hsq, hq2]

/-- The early yaw gives enough horizontal reach for either endpoint
ordering, even when the test point uses the whole weighted radius. -/
theorem wall_switch_early_reach (m C L X r : ℝ)
    (hm : 0 < m) (hC : 1 < C) (hL : C ≤ L)
    (hX : Real.sqrt (L^2-1) ≤ X) (hweight : 1 < m*Real.sqrt (C^2-1))
    (hr : r < m*(L-C)) : 1+r < m*X := by
  have hC2 : 1 ≤ C^2 := by nlinarith
  have hL2 : C^2 ≤ L^2 := (sq_le_sq₀ (by linarith) (by linarith)).2 hL
  have hcroot := Real.sq_sqrt (show 0 ≤ C^2-1 by linarith)
  have hlroot := Real.sq_sqrt (show 0 ≤ L^2-1 by linarith)
  have hmono := Real.sqrt_le_sqrt (show C^2-1 ≤ L^2-1 by linarith)
  have hCpos : 0 < C + Real.sqrt (C^2-1) := by linarith [Real.sqrt_nonneg (C^2-1)]
  have hLpos : 0 < L + Real.sqrt (L^2-1) := by linarith [Real.sqrt_nonneg (L^2-1)]
  have hrec := one_div_le_one_div_of_le hCpos
    (show C + Real.sqrt (C^2-1) ≤ L + Real.sqrt (L^2-1) by linarith)
  have hc : 1/(C + Real.sqrt (C^2-1)) = C - Real.sqrt (C^2-1) := by
    apply (div_eq_iff hCpos.ne').2
    nlinarith only [hcroot]
  have hl : 1/(L + Real.sqrt (L^2-1)) = L - Real.sqrt (L^2-1) := by
    apply (div_eq_iff hLpos.ne').2
    nlinarith only [hlroot]
  rw [hc, hl] at hrec
  have h := mul_le_mul_of_nonneg_left
    (show L-C+Real.sqrt (C^2-1) ≤ X by linarith) hm.le
  nlinarith only [h, hr, hweight]

/-- At the late yaw, either a larger longitudinal weight or a favorable
axial sign suffices for the second wall reach. -/
theorem wall_switch_late_reach (m b C L Y r W : ℝ)
    (hm : 0 < m) (hmb : m ≤ b) (hL : C ≤ L) (hY : 4/5*L ≤ Y)
    (hr : r < m*(L-C)) (hgain : 1 < m*C)
    (hbranch : (m ≤ 4/5*b ∧ W ≤ r ∧ 0 ≤ L) ∨
      (5/4 < m*C ∧ W ≤ 2/3*r)) : 1+W < b*Y := by
  have hb : 0 ≤ b := hm.le.trans hmb
  have hy := mul_le_mul_of_nonneg_left hY hb
  rcases hbranch with ⟨hw, hW, hL0⟩ | ⟨hw, hW⟩
  · have h := mul_le_mul_of_nonneg_right hw hL0
    nlinarith only [h, hy, hW, hr, hgain]
  · have h₁ := mul_le_mul_of_nonneg_right hmb (show 0 ≤ L by
      by_contra! hh
      have h := mul_nonpos_of_nonneg_of_nonpos hm.le (hL.trans hh.le)
      linarith)
    have h₂ := mul_le_mul_of_nonneg_left hL hm.le
    nlinarith only [h₁, h₂, hy, hW, hr, hw]

/-- The midpoint comparison is strict relative to the single-yaw disk. -/
theorem wall_switch_midpoint_four :
    13/25 < Real.sqrt 15 / 2 - Real.sqrt 2 ∧
    Real.sqrt 15 / 2 - Real.sqrt 2 < 53/100 ∧
    2 * (Real.sqrt 15 - 2*Real.sqrt 2) / Real.sqrt 17 < 51/100 ∧
    (9/100 : ℝ)^2+(51/100)^2 < (13/25)^2 := by
  have h15l : 3872/1000 < Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h15u : Real.sqrt 15 < 3873/1000 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h2l : 1414/1000 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2u : Real.sqrt 2 < 1415/1000 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h17 : 4123/1000 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨by linarith, by linarith, ?_, by norm_num⟩
  apply (div_lt_iff₀ (by linarith : 0 < Real.sqrt 17)).2
  linarith

/-- A short diametral chord keeps the whole body in the same perpendicular
slab from the early yaw to the late yaw. -/
theorem full_arc_diameter_comparison (D L X M : ℝ)
    (hD : 3 < D) (hD' : D ≤ 17/4) (hL : 0 ≤ L) (hparam : L^2 = D^2-1)
    (hX : 3/5*L ≤ X) (hM : 3999/1000 ≤ M) : D^2 < (X-1)^2+M^2 := by
  have hd₁ := (sq_lt_sq₀ (by norm_num) (by linarith)).2 hD
  have hd₂ := (sq_le_sq₀ (by linarith) (by norm_num)).2 hD'
  have hl : 2 < L := by
    apply (sq_lt_sq₀ (by norm_num) hL).1
    nlinarith only [hparam, hd₁]
  have hl' : L < 207/50 := by
    apply (sq_lt_sq₀ hL (by norm_num)).1
    nlinarith only [hparam, hd₂]
  have hx := (sq_le_sq₀ (by linarith : 0 ≤ 3/5*L-1)
    (by linarith : 0 ≤ X-1)).2 (show 3/5*L-1 ≤ X-1 by linarith)
  have hm := (sq_le_sq₀ (by norm_num : 0 ≤ (3999/1000 : ℝ))
    (by linarith : 0 ≤ M)).2 hM
  nlinarith only [hparam, hd₂, hl', hx, hm]

theorem material_projection_margins :
    (207/50 : ℝ) < 10*(Real.sqrt 2-1) ∧
    Real.sqrt (((1001/10000)^2+(4001/10000)^2)/(1+(4001/10000)^2)) < 39/100 ∧
    (39/100 : ℝ)+13/100 = 13/25 := by
  have hroot : 707/500 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨by linarith, ?_, by norm_num⟩
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem projection_strip_volumes :
    2*(13/100 : ℝ)*(13/25-(39/100)/2)-(13/100)^2 = 169/2500 ∧
    4*(13/25 : ℝ)*(13/100)-2*(13/100)^2-2*(39/100)*(13/100)-
      2*((13/25)^2*(13/100)-(13/25)*(13/100)^2+(13/100)^3/3)/(1+39/100)
      = 200603/2085000 := by
  norm_num

theorem narrow_arc_projection_margins :
    (21/29 : ℝ) < 5/Real.sqrt 41 ∧
    (2/5 : ℝ) < (21/58)*Real.sqrt 15-1 ∧
    (73/100 : ℝ) < (21/58)*Real.sqrt ((49/10)^2-1)-1 ∧
    Real.sqrt 2-1 < (4/29)*Real.sqrt 15 := by
  have h41 : Real.sqrt 41 < 641/100 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h15 : 3872/1000 < Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h49 : 4796/1000 < Real.sqrt ((49/10)^2-1) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : Real.sqrt 2 < 1415/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

theorem ellipse_ball_example :
    (12/5 : ℝ)/(12/5-5/8)^2+(27/5 : ℝ)/(27/5-5/8)^2 < 1 ∧
    ((5/8 : ℝ)/(12/5-5/8))^2+((5/8 : ℝ)/(27/5-5/8))^2 > (3/8)^2 ∧
    (12/5 : ℝ) < 13/9+2*(109/100)*(3/8)+(3/8)^2 ∧
    (109/100 : ℝ) < Real.sqrt (97/81) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem short_bridge_pair_margins :
    (247/100 : ℝ) < 5*Real.sqrt 15/Real.sqrt 61 ∧
    (247/100-1 : ℝ)^2+16 > (17/4)^2 ∧
    (37/25 : ℝ) < 3*Real.sqrt 15/Real.sqrt 61 ∧
    (37/25 : ℝ) < Real.sqrt 14/2 ∧
    (39/100 : ℝ)+9/100 = 12/25 := by
  have h15 : 3872/1000 < Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h61 : Real.sqrt 61 < 7811/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h14 : 3 < Real.sqrt 14 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨?_, by norm_num, ?_, by linarith, by norm_num⟩
  · exact (lt_div_iff₀ (by positivity)).2 (by linarith)
  · exact (lt_div_iff₀ (by positivity)).2 (by linarith)

/-- Exact comparisons for the early crossing with one or two nonzero
endpoint radii and the two short-chord examples. -/
theorem interior_chord_margins :
    (77/100 : ℝ) < ((7873/2000)^2-2)/((7873/2000)^2+2) ∧
    (1 : ℝ)+(283/200)/(77/100) < 3/4*(7873/2000) ∧
    (1 : ℝ)+(283/200+16/25)/(77/100) < 3/4*(7873/2000+1) ∧
    1/20 < Real.sqrt ((29/10)^2-(7/8)^2)/2 - Real.sqrt (2*(15/16)^2) ∧
    1/40 < Real.sqrt ((59/20)^2-(15/16)^2)/2 - Real.sqrt (1+(15/16)^2) := by
  have hL : 2764/1000 < Real.sqrt ((29/10)^2-(7/8)^2) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hS : Real.sqrt (2*(15/16)^2) < 1326/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hL' : 2797/1000 < Real.sqrt ((59/20)^2-(15/16)^2) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hS' : Real.sqrt (1+(15/16)^2) < 1371/1000 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by linarith, by linarith⟩

/-- The exact area and wall margins for the two direction-free
short-gap section estimates. -/
theorem short_gap_pair_margins :
    (299/100 : ℝ)^2+(1/4)^2 > 9 ∧
    ((4/5 : ℝ)-(22/7)/16)/4 > 3/20 ∧
    (23/8 : ℝ)^2+(43/50)^2 > 9 ∧
    (12/25 : ℝ)^2+(7/50)^2 = (1/2)^2 ∧
    ((22/7 : ℝ)/4) < 4/5 ∧
    ((12/25 : ℝ)-43/100)*(2*(7/50)) = 7/500 ∧
    (7/500 : ℝ)^2/4 = 49/10^6 := by
  norm_num

theorem three_line_example :
    (63/20 : ℝ)^2+2*(1/2)^2 = 4169/400 ∧
    (3069/1000 : ℝ)^2 < 3769/400 ∧
    (325/36 : ℝ) < (3005/1000)^2 ∧
    (2/5 : ℝ)*(3069/1000-3005/1000)>1/40 ∧
    (41/40 : ℝ)^2*(325/36) > 3769/400 ∧
    (3/5 : ℝ)*(3/20)+(2/5)*(67/20)-1/40=281/200 ∧
    (3/5 : ℝ)*(1/5)+(2/5)*(17/5)+1/40=301/200 ∧
    (1/10 : ℝ)*(3/20)*(1/20)=3/4000 := by
  norm_num

end OrourkeSofa
