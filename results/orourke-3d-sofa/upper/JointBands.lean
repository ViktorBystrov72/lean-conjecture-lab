import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace OrourkeSofa

private def cross (x y u v : ℝ) := x*v - y*u

/-- The widths in two bands for the same left end are compared by a
determinant. The common first pose and pitch perturbation cancel in the
difference of their gradients. -/
theorem common_end_determinant (a b c x y u v p q : ℝ) :
    cross (a*x + b*u + p) (a*y + b*v + q)
        (a*x - c*u + p) (a*y - c*v + q) =
      -(b+c) * (a*cross x y u v + cross p q u v) := by
  unfold cross
  ring

/-- With a fixed upper bound on the cancelling pitch correction, the
squared norm in the second slab band is increasing in the base norm. -/
theorem slab_norm_lower (k₀ k e t : ℝ) (he : 0 ≤ e) (hel : e ≤ k₀)
    (hkl : k₀ ≤ k) (ht : t ≤ 1) :
    k₀^2 + e^2 - 2*k₀*e*t ≤ k^2 + e^2 - 2*k*e*t := by
  have het : e*t ≤ e := by
    simpa using mul_le_mul_of_nonneg_left ht he
  have hfactor : 0 ≤ k + k₀ - 2*e*t := by linarith
  have h := mul_nonneg (sub_nonneg.mpr hkl) hfactor
  nlinarith only [h]

/-- The sum-of-coefficients cap also covers the flat part of the density
of the sum of two centered uniform variables. -/
theorem flat_part_bound (a b w : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hab : b ≤ a)
    (hw : 0 ≤ w) (hw' : w ≤ a-b) :
    w*(a+b)^2 ≤ a*(2*w*(a+b)-w^2) := by
  have h1 : 0 ≤ a*(a-b-w) := mul_nonneg ha.le (sub_nonneg.mpr hw')
  have h2 : 0 ≤ b*(a-b) := mul_nonneg hb (sub_nonneg.mpr hab)
  have h3 : 0 ≤ a*(a-b-w) + b*(a-b) := add_nonneg h1 h2
  have h4 := mul_nonneg hw h3
  nlinarith only [h4]

/-- The two endpoint strips for a slab give a single diamond constraint.
The measures enter through the span and the unused parts of the windows. -/
theorem slab_endpoint_diamond (p c L R m N total len : ℝ)
    (hp : 0 ≤ p) (hL : L ≤ m) (hR : N ≤ R)
    (unused : (m - L) + (R - N) ≤ total - len)
    (span : len ≤ N - m)
    (slab_low : -1/2 ≤ p*m + c) (slab_high : p*N + c ≤ 1/2) :
    |p*((L+R)/2) + c| + (p/2)*|R-L-total| ≤ (1+p*(total-2*len))/2 := by
  have mul_L := mul_le_mul_of_nonneg_left hL hp
  have mul_R := mul_le_mul_of_nonneg_left hR hp
  have mul_span := mul_le_mul_of_nonneg_left span hp
  have left_unused : m - L ≤ total - len := by linarith
  have right_unused : R - N ≤ total - len := by linarith
  have mul_left := mul_le_mul_of_nonneg_left left_unused hp
  have mul_right := mul_le_mul_of_nonneg_left right_unused hp
  have left_lower : -1/2 - p*(total-len) ≤ p*L+c := by linarith only [slab_low, mul_left]
  have left_upper : p*L+c ≤ 1/2 - p*len := by linarith only [slab_high, mul_L, mul_span]
  have right_lower : -1/2 + p*len ≤ p*R+c := by linarith only [slab_low, mul_R, mul_span]
  have right_upper : p*R+c ≤ 1/2 + p*(total-len) := by linarith only [slab_high, mul_right]
  rcases le_total 0 (p*((L+R)/2) + c) with hm | hm <;>
    first | rw [abs_of_nonneg hm] | rw [abs_of_nonpos hm]
  all_goals rcases le_total 0 (R-L-total) with hg | hg <;>
    (first | rw [abs_of_nonneg hg] | rw [abs_of_nonpos hg]) <;>
    linarith only [left_lower, left_upper, right_lower, right_upper]

/-- The two endpoint gradients at the diagonal have combined absolute
coefficient sum at most twice the true diagonal window length. -/
theorem diagonal_gradient_sum (a b p : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (hp : 0 ≤ p)
    (unit : a^2+b^2 = 1) (pitch : 1+p ≤ Real.sqrt 2) :
    max a (p*b) + max b (p*a) ≤ Real.sqrt 2 := by
  have ha : 0 ≤ a := hb.trans hab
  have root_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp1 : p ≤ 1 := by linarith
  have hpb' : p*b ≤ b := by simpa using mul_le_mul_of_nonneg_right hp1 hb
  have hpb : p*b ≤ a := hpb'.trans hab
  have ha1 : a ≤ 1 := by
    by_contra! h
    have product := mul_pos (sub_pos.mpr h) (show 0 < a+1 by linarith)
    nlinarith only [product, unit, sq_nonneg b]
  have hsum : a+b ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [unit, sq_nonneg (a-b)]
  have hpa : a+p*a ≤ Real.sqrt 2 := by
    have product := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 1+p by linarith)
    linarith only [product, pitch]
  rw [max_eq_left hpb, add_max]
  exact max_le hsum hpa

/-- Each coordinate of the midpoint and half difference of two square
points shares one half-unit of clearance from the center. -/
theorem square_midpoint_and_half_difference (a b : ℝ)
    (ha : -1/2 ≤ a ∧ a ≤ 1/2) (hb : -1/2 ≤ b ∧ b ≤ 1/2) :
    |(a+b)/2| + |(a-b)/2| ≤ 1/2 := by
  rcases le_total 0 ((a+b)/2) with hsum | hsum <;>
    rcases le_total 0 ((a-b)/2) with hdiff | hdiff
  · rw [abs_of_nonneg hsum, abs_of_nonneg hdiff]
    linarith [ha.2]
  · rw [abs_of_nonneg hsum, abs_of_nonpos hdiff]
    linarith [hb.2]
  · rw [abs_of_nonpos hsum, abs_of_nonneg hdiff]
    linarith [hb.1]
  · rw [abs_of_nonpos hsum, abs_of_nonpos hdiff]
    linarith [ha.1]

/-- Eliminating the unknown midpoint in two one-sided slab bounds
gives four centered corner strips on the half-difference set. -/
theorem half_difference_corner_strip (m₁ m₂ d₁ d₂ h₁ h₂ γ G W : ℝ)
    (hγ : 0 ≤ γ) (hx : |m₁| + |d₁| ≤ 1/2) (hy : |m₂| + |d₂| ≤ 1/2)
    (hG : |G| ≤ W + 2*γ*(h₁*m₁+h₂*m₂)) :
    |G|/2 + γ*(|h₁*d₁|+|h₂*d₂|) ≤ (W + γ*(|h₁|+|h₂|))/2 := by
  have coordinate (m d h : ℝ) (hm : |m|+|d| ≤ 1/2) :
      h * m + |h * d| ≤ |h| / 2 := by
    have hm' : h * m ≤ |h| * |m| := by
      rw [← abs_mul h m]
      exact le_abs_self (h * m)
    have hmul := mul_le_mul_of_nonneg_left hm (abs_nonneg h)
    rw [abs_mul h d]
    nlinarith only [hm', hmul]
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (coordinate m₁ d₁ h₁ hx) (coordinate m₂ d₂ h₂ hy)) hγ
  nlinarith only [hG, hsum]

/-- The unused left and right end lengths share a single budget. Taking
half-differences preserves the budget on either coordinate and on their sum. -/
theorem missing_length_half_difference (a b c d W : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : a+b ≤ W) (h₂ : c+d ≤ W) :
    |(a-c)/2| ≤ W/2 ∧ |(b-d)/2| ≤ W/2 ∧ |(a+b-c-d)/2| ≤ W/2 := by
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith

/-- Two poses with such budgets give a centered hexagon in the two
common-end coordinates. -/
theorem common_end_loss_hexagon (a b c d U V : ℝ)
    (ha : |a| ≤ U/2) (hb : |b| ≤ U/2) (hab : |a+b| ≤ U/2)
    (hc : |c| ≤ V/2) (hd : |d| ≤ V/2) (hcd : |c+d| ≤ V/2) :
    |a-c| ≤ (U+V)/2 ∧ |b-d| ≤ (U+V)/2 ∧ |(a-c)+(b-d)| ≤ (U+V)/2 := by
  have bound (x y : ℝ) (hx : |x| ≤ U/2) (hy : |y| ≤ V/2) : |x-y| ≤ (U+V)/2 := by
    rcases abs_le.mp hx with ⟨hxl,hxh⟩
    rcases abs_le.mp hy with ⟨hyl,hyh⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨bound a c ha hc, bound b d hb hd, ?_⟩
  convert bound (a+b) (c+d) hab hcd using 2
  ring

/-- Pairwise endpoint intervals and the span interval can be eliminated
exactly by testing the overlap of their differences. -/
theorem endpoint_and_span_intervals (a₀ a₁ b₀ b₁ d₀ d₁ : ℝ)
    (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁) (hd : d₀ ≤ d₁) :
    (∃ a b, a₀ ≤ a ∧ a ≤ a₁ ∧ b₀ ≤ b ∧ b ≤ b₁ ∧ d₀ ≤ b-a ∧ b-a ≤ d₁) ↔
      b₀ - a₁ ≤ d₁ ∧ d₀ ≤ b₁ - a₀ := by
  constructor
  · rintro ⟨a,b,hal,hah,hbl,hbh,hdl,hdh⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl,hh⟩
    let d := max d₀ (b₀-a₁)
    have hdl : d₀ ≤ d := le_max_left _ _
    have hd₁ : d ≤ d₁ := max_le hd hl
    have hl' : b₀ - a₁ ≤ d := le_max_right _ _
    have hh' : d ≤ b₁ - a₀ := max_le hh (by linarith)
    let a := max a₀ (b₀-d)
    have hal : a₀ ≤ a := le_max_left _ _
    have hah : a ≤ a₁ := max_le ha (by linarith)
    have hbl : b₀ - d ≤ a := le_max_right _ _
    have hbh : a ≤ b₁ - d := max_le (by linarith) (by linarith)
    exact ⟨a,a+d,hal,hah,by linarith,by linarith,by linarith,by linarith⟩

/-- The distortion of the projected bridge frame from its polar factor
is controlled by the smaller singular value. -/
theorem bridge_polar_angle_identity (k t : ℝ) :
    (1+k)^2*(k*t+(1-t))^2 - 4*k*(k^2*t+(1-t)) =
      (1-k)^2*(1-(1+k)*t)^2 := by
  ring

theorem bridge_core_area_margin :
    1 - 2*(1 - 9*Real.sqrt 2/16)^2 < (23/25 : ℝ) := by
  have hroot : Real.sqrt 2 < 64/45 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have hgap : 1/5 < 1 - 9*Real.sqrt 2/16 := by linarith
  have hs := (sq_lt_sq₀ (by norm_num) (by linarith : 0 ≤ 1 - 9*Real.sqrt 2/16)).2 hgap
  linarith

/-- Errors at two opposite supporting coordinates share a single
center-and-span budget. -/
theorem endpoint_support_budget (center shift error : ℝ)
    (h₁ : |center-shift| ≤ error) (h₂ : |center+shift| ≤ error) :
    |center|+|shift| ≤ error := by
  have hleft := abs_le.mp h₁
  have hright := abs_le.mp h₂
  rcases le_total 0 center with hc | hc <;> rcases le_total 0 shift with hs | hs
  · rw [abs_of_nonneg hc, abs_of_nonneg hs]
    linarith [hright.2]
  · rw [abs_of_nonneg hc, abs_of_nonpos hs]
    linarith [hleft.2]
  · rw [abs_of_nonpos hc, abs_of_nonneg hs]
    linarith [hleft.1]
  · rw [abs_of_nonpos hc, abs_of_nonpos hs]
    linarith [hright.1]

theorem diagonal_support_budget_margin : (77 : ℝ)^2/(4*29*99) < (18/25 : ℝ)^2 := by
  norm_num

/-- After the outer walls, the nearer end furnishes the condition for
the two equal windows, including their overlap. -/
theorem diagonal_midline_span (s center span window : ℝ) :
    (s ≤ center-span/2+window ∨ center+span/2-window ≤ s) ↔
      span ≤ 2*|s-center|+2*window := by
  rcases le_total 0 (s-center) with h | h
  · rw [abs_of_nonneg h]
    constructor
    · rintro (hl | hr)
      · linarith
      · linarith
    · intro hr
      exact Or.inr (by linarith)
  · rw [abs_of_nonpos h]
    constructor
    · rintro (hl | hr)
      · linarith
      · linarith
    · intro hl
      exact Or.inl (by linarith)

theorem bridge_midline_height_margin : (1501/1000 : ℝ) + 4/9 < 2 := by
  norm_num

/-- The stronger per-end envelope gives both signed half-difference bands. -/
theorem paired_end_half_difference (p r u d₁ d₂ g₁ g₂ k₀ k₁ : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hd₁ : u ≤ d₁) (hd₂ : u ≤ d₂)
    (h₁ : |g₁| - p*d₁/2 ≤ k₀) (h₂ : |g₂| - p*d₂/2 ≤ k₀)
    (q₁ : |g₁| + p*(1/2+r)*d₁ ≤ k₁)
    (q₂ : |g₂| + p*(1/2+r)*d₂ ≤ k₁) :
    |g₁-g₂+p*(1/2+r)*(d₁-d₂)| ≤ k₀+k₁-p*r*u ∧
    |g₁-g₂-p*(1/2+r)*(d₁-d₂)| ≤ k₀+k₁-p*r*u := by
  have s₁ := mul_le_mul_of_nonneg_left hd₁ (mul_nonneg hp hr)
  have s₂ := mul_le_mul_of_nonneg_left hd₂ (mul_nonneg hp hr)
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [q₂, h₁, le_abs_self g₂, neg_le_abs g₁, s₁]
  · nlinarith only [q₁, h₂, le_abs_self g₁, neg_le_abs g₂, s₂]
  · nlinarith only [q₁, h₂, le_abs_self g₂, neg_le_abs g₁, s₂]
  · nlinarith only [q₂, h₁, le_abs_self g₁, neg_le_abs g₂, s₁]

private def pairedSecantRows : List (ℚ × ℚ × ℚ) :=
  [(11/10, 2/5, 458257/1000000), (23/20, 3/4, 567890/1000000),
   (6/5, 1, 663324/1000000), (5/4, 3/2, 750000/1000000),
   (13/10, 5/2, 830662/1000000), (27/20, 5, 906917/1000000)]

/-- For each threshold and rate, the third coordinate is a square-root
lower bound used in the secant comparison. -/
theorem paired_end_secant_constants :
    ∀ row ∈ pairedSecantRows,
      0 < row.2.2 ∧ row.2.2^2 ≤ row.1^2-1 ∧
        (1+2*row.2.1)*(1414213/1000000) >
          (1+row.2.1)*row.1+row.2.1*row.1/row.2.2 := by
  intro row h
  simp [pairedSecantRows] at h
  rcases h with h | h | h | h | h | h <;> subst row <;> norm_num

/-- At a marked diagonal the midpoint pitch correction adds to the
aligned transverse component of that pose's own slab normal. -/
theorem marked_slab_gradient_factor (p k : ℝ) (hk : 0 < k) (hq : k^2+p^2=1) :
    k+p*(p/k)=1/k := by
  apply (eq_div_iff (ne_of_gt hk)).2
  calc
    _ = k^2+p*(p/k*k) := by ring
    _ = 1 := by rw [div_mul_cancel₀ p (ne_of_gt hk), ← hq, pow_two p]

theorem marked_slab_half_difference (k p c u a b : ℝ)
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hp : 0 ≤ p) (hu : c ≤ u)
    (ha : |a| ≤ 1/2+p*(c-u)) (hb : |b| ≤ 1/2+p*(c-u)) :
    |k*(a-b)/2| ≤ 1/2 := by
  have hneg : p*(c-u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hu)
  have hd : |a-b| ≤ 1 := by
    linarith only [abs_sub a b, ha, hb, hneg]
  rw [abs_div, abs_mul, abs_of_nonneg hk, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  have hh := mul_le_mul_of_nonneg_left hd hk
  linarith only [hh, hk']

/-- A containing slab constrains two sections using the midpoint of one
common marked diagonal, even when the two poses have different pitches. -/
theorem swept_slab_half_difference (k p c u pd x j e₁ e₂ a₁ a₂ : ℝ)
    (hk : 0 ≤ k) (hj : |j| ≤ pd/2)
    (he₁ : |e₁| ≤ c-u/2) (he₂ : |e₂| ≤ c-u/2)
    (ha₁ : |a₁| ≤ 1/2 - |p| * u/2) (ha₂ : |a₂| ≤ 1/2 - |p| * u/2)
    (hsub : k*x = (a₁-a₂)/2-p*(j+(e₁-e₂)/2)) :
    k * |x| ≤ 1/2 - |p| * (u-c-pd/2) := by
  have ha : |(a₁-a₂)/2| ≤ 1/2 - |p| * u/2 := by
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))]
    linarith only [abs_sub a₁ a₂, ha₁, ha₂]
  have he : |j+(e₁-e₂)/2| ≤ pd/2+c-u/2 := by
    have ht := abs_add_le j ((e₁-e₂)/2)
    rw [abs_div, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at ht
    linarith only [ht, abs_sub e₁ e₂, he₁, he₂, hj]
  have hm := mul_le_mul_of_nonneg_left he (abs_nonneg p)
  calc
    k * |x| = |k*x| := by rw [abs_mul, abs_of_nonneg hk]
    _ ≤ |(a₁-a₂)/2| + |p| * |j+(e₁-e₂)/2| := by
      rw [hsub]
      simpa only [abs_mul] using abs_sub ((a₁-a₂)/2) (p*(j+(e₁-e₂)/2))
    _ ≤ 1/2 - |p| * (u-c-pd/2) := by linarith only [ha, hm]

/-- The two extreme pitches suffice for the uniform transverse width. -/
theorem swept_slab_endpoint_width (q P k K a W : ℝ)
    (hq : 0 ≤ q) (hP : q ≤ P) (hK : 0 ≤ K) (hk : K ≤ k)
    (hqk : k^2+q^2=1) (hPK : K^2+P^2=1)
    (hW : 1 ≤ W) (hend : 1+P*a ≤ W*K) : 1+q*a ≤ W*k := by
  have hP₀ : 0 ≤ P := hq.trans hP
  have hk₀ : 0 ≤ k := hK.trans hk
  rcases hP₀.eq_or_lt with hzero | hpos
  · have hq₀ : q=0 := le_antisymm (hP.trans hzero.ge) hq
    have hk₁ : k=1 := by
      have h := hqk
      rw [hq₀] at h
      nlinarith only [h, hk₀]
    simpa only [hq₀, zero_mul, add_zero, hk₁, mul_one] using hW
  have hc : q*(1+K) ≤ P*(1+k) := calc
    _ ≤ P*(1+K) := mul_le_mul_of_nonneg_right hP (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hP₀
  have hchord : P*(1-k) ≤ q*(1-K) := by
    have hf : 0 < (1+K)*(1+k) := mul_pos (by linarith) (by linarith)
    apply (mul_le_mul_iff_right₀ hf).mp
    calc
      _ = P*(1-k^2)*(1+K) := by ring
      _ = (P*q)*(q*(1+K)) := by rw [show 1-k^2=q^2 by linarith]; ring
      _ ≤ (P*q)*(P*(1+k)) := mul_le_mul_of_nonneg_left hc (mul_nonneg hP₀ hq)
      _ = q*(1-K^2)*(1+k) := by rw [show 1-K^2=P^2 by linarith]; ring
      _ = _ := by ring
  have hleft := mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr hP)
  have hright := mul_le_mul_of_nonneg_left hend hq
  have htarget := mul_le_mul_of_nonneg_left hchord (show 0 ≤ W by linarith)
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith only [hleft, hright, htarget]

theorem swept_slab_unit_width (q k pd c u x : ℝ)
    (hq : 0 ≤ q) (hq' : q ≤ 4/25) (hk : 9/10 ≤ k) (hnorm : k^2+q^2=1)
    (hd : pd ≤ 4/25) (hu : c+1/8 ≤ u)
    (hx : k*|x| ≤ 1/2-q*(u-c-pd/2)) : |x| ≤ 1/2 := by
  have ha : (9/200 : ℝ) ≤ u-c-pd/2 := by linarith
  have hv : (4/25 : ℝ) ≤ 2*(u-c-pd/2)*(1+k) := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 1+k by linarith)
    nlinarith only [h, hk]
  have hdrop : 1-k ≤ 2*q*(u-c-pd/2) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1+k by linarith)).mp
    calc
      _ = q^2 := by nlinarith only [hnorm]
      _ ≤ (4/25)*q := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hq' hq
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hv hq]
  apply (mul_le_mul_iff_left₀ (show 0 < k by linarith)).mp
  linarith only [hx, hdrop]

/-- A sweep in one half-circle attains each prescribed intermediate unit
direction on that side, without a monotonicity assumption. -/
theorem swept_direction_attained (x y : ℝ → ℝ) (a b c s : ℝ)
    (hab : a ≤ b) (hy : ContinuousOn y (Set.Icc a b))
    (hx : ∀ t ∈ Set.Icc a b, 0 ≤ x t) (hy₀ : y a=0)
    (hnorm : ∀ t ∈ Set.Icc a b, (x t)^2+(y t)^2=1)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hsb : s ≤ y b) (hdir : c^2+s^2=1) :
    ∃ t ∈ Set.Icc a b, x t=c ∧ y t=s := by
  have hs' : s ∈ Set.Icc (y a) (y b) := ⟨by rwa [hy₀], hsb⟩
  obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc hab hy hs'
  have htUnit := hnorm t ht
  rw [hyt] at htUnit
  have hsq : (x t)^2=c^2 := by linarith only [htUnit, hdir]
  have hxt := hx t ht
  have hxc : x t=c := le_antisymm ((sq_le_sq₀ hxt hc).mp hsq.le)
    ((sq_le_sq₀ hc hxt).mp hsq.ge)
  exact ⟨t, ht, hxc, hyt⟩

theorem nonzero_sweep_stays_positive (f : ℝ → ℝ) (a b s : ℝ)
    (hcont : ContinuousOn f (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (hpos : 0 < f s)
    (hnonzero : ∀ t ∈ Set.Icc a b, f t ≠ 0) :
    ∀ t ∈ Set.Icc a b, 0 < f t := by
  intro t ht
  by_contra! hbad
  rcases le_total t s with hts | hst
  · have hsub := Set.Icc_subset_Icc ht.1 hs.2
    have hz : (0 : ℝ) ∈ Set.Icc (f t) (f s) := ⟨hbad,hpos.le⟩
    obtain ⟨u,hu,hu₀⟩ := intermediate_value_Icc hts (hcont.mono hsub) hz
    exact hnonzero u (hsub hu) hu₀
  · have hsub := Set.Icc_subset_Icc hs.1 ht.2
    have hz : (0 : ℝ) ∈ Set.Icc (f t) (f s) := ⟨hbad,hpos.le⟩
    obtain ⟨u,hu,hu₀⟩ := intermediate_value_Icc' hst (hcont.mono hsub) hz
    exact hnonzero u (hsub hu) hu₀

theorem swept_hemisphere_projection (p₀ p k₀ k c : ℝ)
    (hp₀ : |p₀| ≤ 4/25) (hp : |p| ≤ 4/25)
    (hk₀ : 987/1000 ≤ k₀) (hk : 987/1000 ≤ k)
    (hdot : 0 < p₀*p+(k₀*k)*c) :
    -(1/38 : ℝ) < c ∧ (c ≤ 0 → 0 < p₀*p) := by
  have hpmax : p₀*p ≤ (4/25 : ℝ)^2 := calc
    _ ≤ |p₀*p| := le_abs_self _
    _ = |p₀| * |p| := abs_mul _ _
    _ ≤ (4/25)*(4/25) := mul_le_mul hp₀ hp (abs_nonneg _) (by norm_num)
    _ = _ := by ring
  have hkmin : (987/1000 : ℝ)^2 ≤ k₀*k := calc
    _ = (987/1000)*(987/1000) := by ring
    _ ≤ (987/1000)*k := mul_le_mul_of_nonneg_left hk (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hk₀ (by linarith)
  have hkpos : 0 ≤ k₀*k := mul_nonneg (by linarith) (by linarith)
  constructor
  · by_contra! hbad
    have hprod := mul_le_mul_of_nonneg_left hbad hkpos
    linarith only [hprod,hkmin,hpmax,hdot]
  · intro hbad
    have hprod := mul_nonpos_of_nonneg_of_nonpos hkpos hbad
    linarith only [hprod,hdot]

/-- A long material chord gives the exact admissible pitches for a prescribed
unit transverse normal in the two-point slab test. -/
theorem slab_pitch_interval_from_chord (σ d q : ℝ) (hσ : 1 < σ) :
    (σ*q+d)^2 ≤ 1+q^2 ↔
      (-σ*d-Real.sqrt (σ^2+d^2-1))/(σ^2-1) ≤ q ∧
      q ≤ (-σ*d+Real.sqrt (σ^2+d^2-1))/(σ^2-1) := by
  have hσpos : 0 ≤ σ := by linarith
  have hσsq := (sq_lt_sq₀ (show 0 ≤ (1 : ℝ) by norm_num) hσpos).2 hσ
  have hcoef : 0 < σ^2-1 := by nlinarith only [hσsq]
  have hrad : 0 ≤ σ^2+d^2-1 := by nlinarith only [hσsq,sq_nonneg d]
  have hroot := Real.sq_sqrt hrad
  calc
    (σ*q+d)^2 ≤ 1+q^2 ↔ (σ^2-1)*((σ*q+d)^2) ≤ (σ^2-1)*(1+q^2) := by
      constructor
      · intro h
        exact mul_le_mul_of_nonneg_left h hcoef.le
      · intro h
        by_contra! hn
        exact (not_le_of_gt (mul_lt_mul_of_pos_left hn hcoef)) h
    _ ↔ ((σ^2-1)*q+σ*d)^2 ≤ σ^2+d^2-1 := by
      constructor <;> intro h <;> nlinarith only [h]
    _ ↔ |(σ^2-1)*q+σ*d| ≤ Real.sqrt (σ^2+d^2-1) := by
      have hh := sq_le_sq₀ (abs_nonneg ((σ^2-1)*q+σ*d))
        (Real.sqrt_nonneg (σ^2+d^2-1))
      rw [sq_abs,hroot] at hh
      exact hh
    _ ↔ _ := by
      rw [abs_le]
      constructor
      · rintro ⟨ha,hb⟩
        exact ⟨(div_le_iff₀ hcoef).2 (by linarith), (le_div_iff₀ hcoef).2 (by linarith)⟩
      · rintro ⟨ha,hb⟩
        have ha' := (div_le_iff₀ hcoef).1 ha
        have hb' := (le_div_iff₀ hcoef).1 hb
        exact ⟨by linarith,by linarith⟩

theorem positive_pitch_chord_obstruction (σ q d : ℝ)
    (hσ : 1 ≤ σ) (hq : 0 < q) (hd : 1 ≤ d) :
    1+q^2 < (σ*q+d)^2 := by
  have h := mul_le_mul_of_nonneg_right hσ hq.le
  have hl : 1+q ≤ σ*q+d := by linarith
  have hsq := (sq_le_sq₀ (by linarith : 0 ≤ 1+q)
    (by linarith : 0 ≤ σ*q+d)).2 hl
  nlinarith only [hq,hsq]

theorem half_transition_swept_directions
    (x y z : ℕ) (h : (x,y,z) ∈ [(253,204,325),(55,48,73),(72,65,97),(21,20,29)]) :
    x^2+y^2=z^2 ∧ 4*x<5*y ∧ y<x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h <;> rcases h with ⟨rfl,rfl,rfl⟩ <;> norm_num

/-- Two orthogonal containing slabs give a unit strip perpendicular to the
first projected normal once the common section tail is sufficiently long. -/
theorem perpendicular_slab_unit_width (p q k H A x : ℝ)
    (hp : p ≤ 4/25) (hq : 0 ≤ q) (hq' : q ≤ 4/25) (hk : 0 < k)
    (hH : (9/10)*k ≤ H) (hunit : H^2+q^2=k^2) (ha : 1/8 ≤ A)
    (hx : 2*k*H*|x| ≤ k^2+q*(p-2*A)) : |x| ≤ 1/2 := by
  have hpos : 0 < H := by linarith
  have hc : q*k ≤ (2*A-p)*(k+H) := calc
    _ ≤ (4/25)*k := mul_le_mul_of_nonneg_right hq' hk.le
    _ ≤ (9/100)*(k+H) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hgap : k^2-k*H ≤ q*(2*A-p) := by
    apply (mul_le_mul_iff_right₀ (show 0 < k+H by linarith)).mp
    calc
      _ = k*(k^2-H^2) := by ring
      _ = q*(q*k) := by rw [show k^2-H^2=q^2 by linarith]; ring
      _ ≤ q*((2*A-p)*(k+H)) := mul_le_mul_of_nonneg_left hc hq
      _ = _ := by ring
  have hweight : 0 < 2*k*H := mul_pos (mul_pos (by norm_num) hk) hpos
  apply (mul_le_mul_iff_left₀ hweight).mp
  linarith only [hx, hgap]

/-- Replacing a transverse direction by its orthogonal-pair counterpart
only adds the error in its two basis coordinates. -/
theorem near_perpendicular_companion_width (x y t t₀ s s₀ U W : ℝ)
    (ht : |t| ≤ 1/25) (ht₀ : |t₀| ≤ 1/25)
    (hs : 24/25 ≤ s) (hs₀ : 24/25 ≤ s₀)
    (hunit : s^2+t^2=1) (hunit₀ : s₀^2+t₀^2=1)
    (hx : |x| ≤ U) (hU : U ≤ 26/25) (hy : |y| ≤ 10/7)
    (hW : |t*x+s*y| ≤ W) :
    s₀ * |y| ≤ W + |t₀| * U + (2309/2100) * |t-t₀| := by
  have hpos : 0 < s+s₀ := by linarith
  have hidentity : (s-s₀)*(s+s₀) = -((t-t₀)*(t+t₀)) := by
    nlinarith only [hunit, hunit₀]
  have habs := congrArg abs hidentity
  have hdiff : |s-s₀| * (s+s₀) = |t-t₀| * |t+t₀| := by
    simpa only [abs_neg, abs_mul, abs_of_pos hpos] using habs
  have hsum : |t+t₀| ≤ (s+s₀)/24 := by
    linarith only [abs_add_le t t₀, ht, ht₀, hs, hs₀]
  have herror : |s-s₀| ≤ |t-t₀|/24 := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      _ = |t-t₀| * |t+t₀| := hdiff
      _ ≤ |t-t₀| * ((s+s₀)/24) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = (|t-t₀|/24)*(s+s₀) := by ring
  have hfirst : |(t₀-t)*x| ≤ |t-t₀| * (26/25) := by
    rw [abs_mul, abs_sub_comm t₀ t]
    exact mul_le_mul_of_nonneg_left (hx.trans hU) (abs_nonneg _)
  have hsecond : |(s₀-s)*y| ≤ (|t-t₀|/24)*(10/7) := by
    rw [abs_mul, abs_sub_comm s₀ s]
    exact mul_le_mul herror hy (abs_nonneg _) (by positivity)
  have hprimary : |t₀*x| ≤ |t₀| * U := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  calc
    s₀ * |y| = |s₀*y| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s₀)]
    _ = |(t*x+s*y)+(-(t₀*x))+((t₀-t)*x)+((s₀-s)*y)| := by congr 1; ring
    _ ≤ |t*x+s*y| + |-(t₀*x)| + |(t₀-t)*x| + |(s₀-s)*y| := by
      linarith only [abs_add_le ((t*x+s*y)+(-(t₀*x))+((t₀-t)*x)) ((s₀-s)*y),
        abs_add_le ((t*x+s*y)+(-(t₀*x))) ((t₀-t)*x), abs_add_le (t*x+s*y) (-(t₀*x))]
    _ ≤ _ := by rw [abs_neg]; linarith only [hW, hprimary, hfirst, hsecond]

open Set MeasureTheory in
/-- The integral of a nonincreasing slice length on the positive half-line
grows at most linearly with the radius of a centered strip. -/
theorem centered_strip_integral_growth (f : ℝ → ℝ) (b e : ℝ)
    (hb : 0 < b) (he : 0 ≤ e) (hf : AntitoneOn f (Ici 0))
    (hsmall : IntervalIntegrable f volume 0 b)
    (hlarge : IntervalIntegrable f volume 0 (b+e)) :
    (∫ x in (0:ℝ)..(b+e), f x) ≤ (1+e/b)*(∫ x in (0:ℝ)..b, f x) := by
  let k := 1+e/b
  have hk : 1 ≤ k := le_add_of_nonneg_right (div_nonneg he hb.le)
  have hkpos : 0 < k := by linarith
  have hkb : k*b=b+e := by dsimp [k]; field_simp
  have hbk : (b+e)/k=b := (div_eq_iff hkpos.ne').mpr (by linarith only [hkb, mul_comm b k])
  have hcomp : IntervalIntegrable (fun x => f (k*x)) volume 0 b := by
    simpa only [zero_div, hbk] using hlarge.comp_mul_left (c := k)
  have hmono : (∫ x in (0:ℝ)..b, f (k*x)) ≤ ∫ x in (0:ℝ)..b, f x := by
    apply intervalIntegral.integral_mono_on hb.le hcomp hsmall
    intro x hx
    have hx' : 0 ≤ x := hx.1
    have hmul : x ≤ k*x := by simpa using mul_le_mul_of_nonneg_right hk hx'
    exact hf hx' (hx'.trans hmul) hmul
  calc
    _ = k*(∫ x in (0:ℝ)..b, f (k*x)) := by
      simpa only [mul_zero, hkb, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := b) f k).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono hkpos.le

theorem near_orthogonal_slab_constants :
    (1-(4/25 : ℝ)^2) > (987/1000)^2 ∧
    1-2*(4/25 : ℝ)^2 > (97/100)^2 ∧
    (4/25 : ℝ)^2+1/100 < (987/1000)^2/25 ∧
    1-(1/25 : ℝ)^2 > (24/25)^2 ∧
    1+(4/25 : ℝ)^2 < (26/25)*(987/1000) ∧
    (2309/2100 : ℝ) < (8/7)*(97/100) ∧
    (1+8/(7*132))*(22999975080/10^10 : ℝ) < 58/25 ∧
    (1+8/(7*110))*(22960816903/10^10 : ℝ) < 58/25 ∧
    (1+100/(97*120))*(22999975080/10^10 : ℝ) < 58/25 ∧
    (1+100/(97*100))*(22960816903/10^10 : ℝ) < 58/25 := by
  norm_num

theorem near_bisector_projected_margin :
    ((2/7+5/9)*(9/1000) : ℝ) < 1/132 ∧
    (9/5 : ℝ)^2 < 2*(1+(4/5)^2) := by
  norm_num

theorem averaged_bisector_constants :
    let error : ℝ := (50/99)*(130/(9*360^2)+7/(10*360))
    (49/50 : ℝ)^2 < 1-(4/25)^2-(1/9)^2 ∧
    (25/7 : ℝ) < (11/3)*(987/1000) ∧
    (4/25 : ℝ)*(11/3)+1/9 < 7/10 ∧
    0 < 1-error ∧
    1/112+11/1080 < (1-error)/50 ∧
    1-(49/50 : ℝ)^2 < (49/50)^2*(1/4)^2 ∧
    (23184/10000 : ℝ)+(23/4)*(error/(2-error))*(1/4) < 58/25 ∧
    (1-41/50 : ℝ)^2 < (99/1000)^2*2*(1+(41/50)^2) ∧
    (9948/10000 : ℝ)^2 < 1-(197/10000)^2-(99/1000)^2 ∧
    (197/10000 : ℝ) < (9948/10000)/50 ∧
    (11/560 : ℝ) < 197/10000 ∧
    1-(9948/10000 : ℝ)^2 < (9948/10000)^2*(13/125)^2 ∧
    (23184/10000 : ℝ)+(23/4)*(1-9948/10000)/(1+9948/10000)*(13/125) < 58/25 ∧
    (99/100 : ℝ)^2 < 1-(9/1000)^2-(1/9)^2 ∧
    (9/1000 : ℝ) < (99/100)/100 ∧
    1-(99/100 : ℝ)^2 < (99/100)^2*(3/20)^2 ∧
    (23153456644/10^10 : ℝ)+(23/4)*(1-99/100)/(1+99/100)*(3/20) < 58/25 ∧
    1-(1/50 : ℝ)^2 > 2*(7/10)^2 ∧
    2*(2/3+1/35 : ℝ)^2 < (987/1000)^2 := by
  norm_num

theorem two_slab_normal_mixture_identity (w c : ℝ) :
    w^2+(1-w)^2+2*w*(1-w)*c=1-2*w*(1-w)*(1-c) := by
  ring

theorem bisector_normal_cap_constants :
    1-(199/200 : ℝ)^2 < (199/200)^2*(101/1000)^2 ∧
    (23153456644/10^10 : ℝ)+3*(23/4)*(1-199/200)*(101/1000)/(1+199/200)
      +60*(23/4)*(1/200000)/(7*(199/200)) < 58/25 ∧
    (199/200 : ℝ)^2 < 1-(99/1000)^2 := by
  norm_num

theorem high_ratio_pitch_sign_constants :
    let rho : ℝ := 19617/20000
    rho^2 < (987/1000)^2*(1-(1/9)^2) ∧
    1-rho^2 < rho^2/25 ∧
    (9/10 : ℝ)^2 < 1-(2/5)^2 ∧
    (7/10 : ℝ)^2 < 1-(7/10)^2 ∧
    (24/25 : ℝ)^2 < 1-(1/4)^2 ∧
    (47/50 : ℝ)^2 < 1-(9/28)^2 ∧
    (1/4 : ℝ)/(1+24/25) < 13/100 ∧
    (9/28 : ℝ)/(1+47/50) < 1/6 ∧
    (1/8 : ℝ)^2/(1+24/25) < 1/125 ∧
    (9/56 : ℝ)^2/(1+47/50) < 27/2000 ∧
    (23/4 : ℝ)*(1/125)*(13/100)/(2-1/125) < 41/10000 ∧
    (25/7 : ℝ)*(27/2000)*(1/6)/(2-27/2000) < 41/10000 ∧
    (100/49 : ℝ)*(1-rho)/(5*(1+rho)) < 41/10000 ∧
    (23078586244/10^10 : ℝ)+41/10000 < 2312/1000 ∧
    (23153589000/10^10 : ℝ)+41/10000 < 58/25 ∧
    (4/25 : ℝ) < (987/1000)/6 ∧
    (23078586244/10^10 : ℝ)+(10/7)*(1-987/1000)/(6*(1+987/1000)) < 231/100 ∧
    (999999/1000000 : ℝ)^2 < 1-(1/2000)^2 ∧
    1+(23/4 : ℝ)/2000 < (999999/1000000)*(1+29/10000) ∧
    (23078586244/10^10 : ℝ)+4*(29/10000)/(987/1000) < 58/25 ∧
    (23078586244/10^10 : ℝ)+41/10000+1/125 < 58/25 ∧
    (23/10 : ℝ) < (23078586244/10^10)+41/10000 := by
  norm_num

theorem reflected_high_ratio_width_constants :
    let k : ℝ := 987/1000
    let d : ℝ := 1/400
    (9999/10000 : ℝ)^2 < 1-(1/100)^2 ∧
    1+d < (9999/10000)*(1+27/10000) ∧
    (23078586244/10^10 : ℝ)+4*(27/10000)/k < 58/25 ∧
    (10/7)/k*((1/100)^2/(1+k)+d)^2/(1/100) < 1/400 ∧
    (10/7)/k*((4/25)^2/(1+k)+d)^2/(4/25) < 1/400 ∧
    (23078586244/10^10 : ℝ)+1/400 < 58/25 := by
  norm_num

/-- Once the projected dot product is small, the margin forces a pitch
whose contribution to the fixed chord leaves less transverse allowance. -/
theorem signed_arc_chord_bound (q₀ q t m σ d : ℝ)
    (hq₀ : 0 < q₀) (hq : 0 ≤ q) (hqmax : q ≤ 1/6)
    (hσ : 1/12 < σ) (hdot : m < q₀*q+t)
    (hslab : (σ*q+d)^2 ≤ 1+q^2) :
    q₀*d-(σ-1/12)*t < q₀-(σ-1/12)*m := by
  have hproduct := mul_nonneg hq (sub_nonneg.mpr hqmax)
  have hsq : 1+q^2 ≤ (1+q/12)^2 := by nlinarith only [hproduct, sq_nonneg q]
  have hpos : 0 ≤ 1+q/12 := by linarith only [hq]
  have hbound : σ*q+d ≤ 1+q/12 := by
    have hle := (sq_le_sq₀ (abs_nonneg (σ*q+d)) hpos).mp (by
      simpa only [sq_abs] using hslab.trans hsq)
    exact (le_abs_self _).trans hle
  have hc := mul_le_mul_of_nonneg_left (show d ≤ 1-(σ-1/12)*q by
    linarith only [hbound]) hq₀.le
  have hd := mul_lt_mul_of_pos_left (show m-t < q₀*q by linarith only [hdot])
    (sub_pos.mpr hσ)
  nlinarith only [hc, hd]

theorem signed_arc_chord_sample :
    (4*5-12 : ℝ)/13=8/13 ∧
    (1 : ℝ)-(217/60)*(9991/(132*600))=2583953/4752000 ∧
    (2583953/4752000 : ℝ) < 8/13 ∧
    ((529523/130117 : ℝ)*(1/100)+8/13)^2 < 1+(1/100)^2 := by
  norm_num

theorem weighted_wing_chord_square (x y z a b : ℝ) :
    (y+a*x+b*z)^2 ≤ (1+a^2+b^2)*(x^2+y^2+z^2) := by
  nlinarith only [sq_nonneg (x-a*y), sq_nonneg (z-b*y), sq_nonneg (b*x-a*z)]

theorem wing_mass_chord_constants :
    (40437/10000 : ℝ)^2*(1+(49/576)^2) < (4+7/120)^2 ∧
    (7/120 : ℝ)^2 = 2*(49/576)*(1/50) ∧
    (3/16 : ℝ)*(40437/10000)+(40437/10000)/(3999/1000)-1 = 164091563/213280000 ∧
    (1/8 : ℝ)*(40437/10000)+(40437/10000)/(3999/1000)-1 = 55094521/106640000 := by
  norm_num

theorem signed_wing_mass_constants :
    (14143/10000 : ℝ)^2 > 2 ∧
    1-(1/8 : ℝ)-(4/25)^2 > (23/25)^2 ∧
    (14143/10000-4*(261/800) : ℝ)^2 < 2*(23/25)*(261/800)/50 ∧
    (108/1000 : ℝ)^2 < 2*(23/25)*(8/25)/50 ∧
    (14143/10000 - 4*(8/25) - 108/1000 : ℝ) = 263/10000 ∧
    2*(1-(8/25 : ℝ)^2) < (67/50)^2 ∧
    2*(3/50 : ℝ)^2/(2*(43/50)*(8/25)) < 1/50 ∧
    1-(1/8 : ℝ) > (93/100)^2 ∧
    1-(1/8 : ℝ)/(1+93/100) > 187/200 ∧
    (14143/10000-4*(163/500) : ℝ)^2 < 2*(163/500)*(187/200)/50 ∧
    1-(163/500 : ℝ)^2 > (189/200)^2 ∧
    (7/93 : ℝ)^2 < (1-4/5)^2 / (2*(1+(4/5)^2)) := by
  norm_num

theorem companion_width_derivative_numerator (k q b : ℝ) :
    b*(k^2-q^2)+q*(k^2+q*b)=k^2*(b+q) := by
  ring

theorem high_layer_companion_constants :
    (1-(4/25 : ℝ)^2-(261/800)^2) > 1/2 ∧
    (1-(4/25 : ℝ)^2-(261/800)^2)^3 > (4/5)^2 ∧
    (22960816903/10^10 : ℝ)+(5/4)*(261/800-15976/100000)*(2*(4/25)+261/800)^2/4 < 58/25 ∧
    (2*(14143/10000)/(987/1000)-14142/10000 : ℝ) < 73/50 ∧
    (49/50 : ℝ)^2 < 1-(4/25)^2-(1/160)^2 ∧
    (14143/10000 : ℝ)/(987/1000) < 1434/1000 ∧
    (22960816903/10^10 : ℝ)+(50/49)*(50/49+1434/1000)*(1/160)*(73/50) < 58/25 := by
  norm_num

theorem low_inclination_positive_quadrant :
    1-(12/25 : ℝ)^2-(3/25)^2 > (869/1000)^2 := by
  norm_num

theorem three_wall_deficit_sample :
    (1927487/1460125 - 4*(8830971/31278125) + 5/200 : ℝ)^3 <
      6*(27920472/31278125-1/200)*(8830971/31278125-1/200)*(439604/1251125-1/200)/50 ∧
    |(-72755680/116915129 : ℝ)| < 1 ∧ |(2803736388/2922878225 : ℝ)| < 1 := by
  norm_num

theorem three_wall_deficit_uniform_constants :
    ((23/25)*(117/125)-(9/25)*(4/25)*(44/125) : ℝ) > 21/25 ∧
    ((147/500)*(117/125)+(23/25)*(1/20)*(44/125) : ℝ) > 29/100 ∧
    ((987/1000)*(44/125) : ℝ) > 347/1000 ∧
    (9*(117/125)+44/125 : ℝ)^2 < 41*(343/250)^2 ∧
    (343/250-4*(29/100) : ℝ)^3 < 6*(21/25)*(29/100)*(347/1000)/50 := by
  norm_num

theorem positive_boundary_wing_chord_sample :
    (579593/432197+(5312325/6295661)*(3627/5000)-4*(2694520/6295661) : ℝ)^3 <
      6*(5312325/6295661)*(2694520/6295661)*(119892/370333)/50 ∧
    (40652/10000 : ℝ)^2 < 16+(3627/5000)^2 ∧
    (579593/432197+1/10000+(5312325/6295661+1/10000)*(181/250)
      -4*(2694520/6295661-1/10000) : ℝ)^3 <
      6*(5312325/6295661-1/10000)*(2694520/6295661-1/10000)*(119892/370333-1/10000)/50 ∧
    (40649/10000 : ℝ)^2 < 16+(181/250)^2 := by
  norm_num

theorem positive_boundary_opposed_marks_margin :
    (4*(149865/170153-1/1000)+(79928/170153-1/1000)*(181/250) : ℝ) >
      (2*(14143/10000)+1)*(1+2/500)+4/500 := by
  norm_num

theorem wall_support_midpoint_height (a b : ℝ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 5 ≤ b ∧ b ≤ 6) :
    |(a+b)/2-3| ≤ 1/2 ∧ |(a+b)/2-3| ≤ (b-a-4)/2 := by
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem fixed_wall_gap_radii :
    (1/8 : ℝ) < (1/2-73/500)^2 ∧ (3/8 : ℝ) < (7/8-73/500)^2 ∧
    (61/100 : ℝ)^2 < 73/196 ∧
    2*(33/50 : ℝ)^2+(21/61)^2 < 1 ∧
    2*(33/50 : ℝ)^2+(25/61)^2 < (51/50)^2 ∧
    2*(33/100 : ℝ)^2+(1/4)^2 < (53/100)^2 ∧
    2*(33/100 : ℝ)^2+(71/100)^2 < (7/8)^2 := by
  norm_num

/-- Moving the two fixed material points perturbs the three deficit terms
by the weighted errors in their corresponding world coordinates. -/
theorem moved_wall_deficit_budget (x y z f g h d a b δx δy δz width : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hx : d-δx ≤ x) (hy : 4+a-δy ≤ y) (hz : b-δz ≤ z)
    (hwidth : f*x+g*y+h*z ≤ width) :
    f*d+g*a+h*b ≤ width-4*g+f*δx+g*δy+h*δz := by
  have hxd := mul_le_mul_of_nonneg_left hx hf
  have hyd := mul_le_mul_of_nonneg_left hy hg
  have hzd := mul_le_mul_of_nonneg_left hz hh
  nlinarith only [hxd, hyd, hzd, hwidth]

theorem paired_yaw_internal_gap (t g : ℝ) (ht : 1 < t) (hg : 0 ≤ g)
    (hspan : 2*t+g ≤ t+t/Real.sqrt (t^2-1)) :
    (t+g)^2*(t^2-1) ≤ t^2 := by
  have ht' : 0 < t := by linarith
  have hsq := (sq_lt_sq₀ (show 0 ≤ (1 : ℝ) by norm_num) ht'.le).2 ht
  have hrad : 0 < t^2-1 := by linarith
  have hroot := Real.sqrt_pos.2 hrad
  have hmul : (t+g)*Real.sqrt (t^2-1) ≤ t :=
    (le_div_iff₀ hroot).mp (by linarith only [hspan])
  have hleft : 0 ≤ (t+g)*Real.sqrt (t^2-1) :=
    mul_nonneg (add_nonneg ht'.le hg) hroot.le
  have h := (sq_le_sq₀ hleft ht'.le).2 hmul
  simpa only [mul_pow, Real.sq_sqrt hrad.le] using h

theorem paired_yaw_gap_test_monotone (a b g : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hg : 0 ≤ g) :
    (a+g)^2*(1-1/a^2) ≤ (b+g)^2*(1-1/b^2) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := ha₀.trans_le hab
  have hsq : a^2 ≤ b^2 := (sq_le_sq₀ ha₀.le hb₀.le).2 hab
  have hinv : 1/b^2 ≤ 1/a^2 := one_div_le_one_div_of_le (sq_pos_of_ne_zero ha₀.ne') hsq
  have habsq : 1 ≤ a^2 := by
    simpa using (sq_le_sq₀ (show 0 ≤ (1:ℝ) by norm_num) ha₀.le).2 ha
  have hpos : 0 ≤ 1-1/a^2 := sub_nonneg.mpr ((div_le_one₀
    (sq_pos_of_ne_zero ha₀.ne')).2 habsq)
  have hadd : a+g ≤ b+g := by linarith only [hab]
  exact mul_le_mul ((sq_le_sq₀ (add_nonneg ha₀.le hg) (add_nonneg hb₀.le hg)).2
    hadd) (sub_le_sub_left hinv 1) hpos (sq_nonneg _)

theorem paired_yaw_gap_test_failure (a b g : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hg : 0 ≤ g)
    (hbad : a^2 < (a+g)^2*(a^2-1)) : b^2 < (b+g)^2*(b^2-1) := by
  have ha₀ : 0 < a := by linarith
  have hb₀ : 0 < b := ha₀.trans_le hab
  have factor (t : ℝ) (ht : t ≠ 0) :
      (t+g)^2*(t^2-1)/t^2 = (t+g)^2*(1-1/t^2) := by
    field_simp [ht]
  have h : (1 : ℝ) < (a+g)^2*(a^2-1)/a^2 :=
    (lt_div_iff₀ (sq_pos_of_ne_zero ha₀.ne')).2 (by simpa using hbad)
  rw [factor a ha₀.ne'] at h
  have ht := h.trans_le (paired_yaw_gap_test_monotone a b g ha hab hg)
  rw [← factor b hb₀.ne'] at ht
  simpa using (lt_div_iff₀ (sq_pos_of_ne_zero hb₀.ne')).1 ht

theorem crossing_x_height_interval (A τ x y a b : ℝ) (hA : 0 < A)
    (hx : A*x=y-1-τ) :
    (a ≤ x ∧ x ≤ b) ↔ (1+τ+A*a ≤ y ∧ y ≤ 1+τ+A*b) := by
  constructor
  · rintro ⟨hla,hub⟩
    have hl := mul_le_mul_of_nonneg_left hla hA.le
    have hu := mul_le_mul_of_nonneg_left hub hA.le
    exact ⟨by linarith only [hx,hl],by linarith only [hx,hu]⟩
  · rintro ⟨hla,hub⟩
    exact ⟨(mul_le_mul_iff_right₀ hA).1 (by linarith only [hx,hla]),
      (mul_le_mul_iff_right₀ hA).1 (by linarith only [hx,hub])⟩

theorem slab_height_interval_positive_slope (q ζ y a b : ℝ) (hq : 0 < q) :
    (a ≤ ζ+q*(y-3) ∧ ζ+q*(y-3) ≤ b) ↔
      (3+(a-ζ)/q ≤ y ∧ y ≤ 3+(b-ζ)/q) := by
  constructor
  · rintro ⟨hl,hu⟩
    have hlow := (div_le_iff₀ hq).2 (show a-ζ ≤ (y-3)*q by nlinarith only [hl])
    have hhigh := (le_div_iff₀ hq).2 (show (y-3)*q ≤ b-ζ by nlinarith only [hu])
    exact ⟨by linarith only [hlow],by linarith only [hhigh]⟩
  · rintro ⟨hl,hu⟩
    have hlow := (div_le_iff₀ hq).1 (show (a-ζ)/q ≤ y-3 by linarith only [hl])
    have hhigh := (le_div_iff₀ hq).1 (show y-3 ≤ (b-ζ)/q by linarith only [hu])
    exact ⟨by nlinarith only [hlow],by nlinarith only [hhigh]⟩

/-- The three height windows include every wall equality of the closed corridor. -/
theorem corridor_line_decomposition (A τ x y z : ℝ) (hA : 0 < A)
    (hx : A*x=y-1-τ) :
    (x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 6 ∧ 0 ≤ z ∧ (0 ≤ x ∨ y ≤ 1) ∧ (z ≤ 1 ∨ 5 ≤ y)) ↔
    (0 ≤ y ∧ y ≤ 6 ∧ 0 ≤ z ∧
      ((y ≤ 1 ∧ y ≤ 1+τ ∧ z ≤ 1) ∨
        (1+τ ≤ y ∧ y ≤ 1+τ+A ∧ z ≤ 1) ∨
        (1+τ ≤ y ∧ y ≤ 1+τ+A ∧ 5 ≤ y ∧ 1 ≤ z))) := by
  constructor
  · rintro ⟨hxr,hylo,hyhi,hzlo,hlower,hupper⟩
    refine ⟨hylo,hyhi,hzlo,?_⟩
    by_cases hx₀ : 0 ≤ x
    · have hright := (crossing_x_height_interval A τ x y 0 1 hA hx).1 ⟨hx₀,hxr⟩
      by_cases hz₁ : z ≤ 1
      · exact Or.inr (Or.inl ⟨by simpa using hright.1,by simpa using hright.2,hz₁⟩)
      · exact Or.inr (Or.inr ⟨by simpa using hright.1,by simpa using hright.2,
          hupper.resolve_left hz₁, (lt_of_not_ge hz₁).le⟩)
    · have hleft := hlower.resolve_left hx₀
      have hmul := mul_nonpos_of_nonneg_of_nonpos hA.le (lt_of_not_ge hx₀).le
      exact Or.inl ⟨hleft,by linarith only [hx,hmul],hupper.resolve_right (by linarith only [hleft])⟩
  · rintro ⟨hylo,hyhi,hzlo,hbranch⟩
    rcases hbranch with hleft | hright | hupper
    · have hmul : A*x ≤ 0 := by linarith only [hx,hleft.2.1]
      have hx₀ : x ≤ 0 := (mul_le_mul_iff_right₀ hA).1 (by simpa using hmul)
      exact ⟨by linarith only [hx₀],hylo,hyhi,hzlo,Or.inr hleft.1,Or.inl hleft.2.2⟩
    · have hh := (crossing_x_height_interval A τ x y 0 1 hA hx).2
        ⟨by simpa using hright.1,by simpa using hright.2.1⟩
      exact ⟨hh.2,hylo,hyhi,hzlo,Or.inl hh.1,Or.inl hright.2.2⟩
    · have hh := (crossing_x_height_interval A τ x y 0 1 hA hx).2
        ⟨by simpa using hupper.1,by simpa using hupper.2.1⟩
      exact ⟨hh.2,hylo,hyhi,hzlo,Or.inl hh.1,Or.inr hupper.2.2.1⟩

theorem both_wings_line_cutoff : 4*(1-1/Real.sqrt 5) < (2212/1000 : ℝ) := by
  have hroot : 0 < Real.sqrt (5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsq : ((4-2212/1000)*Real.sqrt 5)^2 < (4 : ℝ)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have hleft : 0 ≤ (4-2212/1000)*Real.sqrt (5 : ℝ) :=
    mul_nonneg (by norm_num) hroot.le
  have h := (sq_lt_sq₀ hleft (by norm_num : (0:ℝ) ≤ 4)).1 hsq
  have hdiv := (lt_div_iff₀ hroot).2 h
  have hright : 4-(2212/1000 : ℝ) < 4*(1/Real.sqrt 5) := by
    simpa only [div_eq_mul_inv,one_mul] using hdiv
  linarith only [hright]

open Set MeasureTheory in
theorem material_missing_inside_span (S G : Set ℝ) (m n : ℝ)
    (hmn : m ≤ n) (hwithin : S ⊆ Icc m n) (hmissing : G ⊆ Icc m n)
    (hmeas : MeasurableSet G) (hgap : Disjoint S G) :
    (volume S).toReal+(volume G).toReal ≤ n-m := by
  have hfull : volume (Icc m n) < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hfinite : volume S ≠ ⊤ := ne_of_lt ((measure_mono hwithin).trans_lt hfull)
  have hgapFinite : volume G ≠ ⊤ := ne_of_lt ((measure_mono hmissing).trans_lt hfull)
  have hbound : volume (S ∪ G) ≤ ENNReal.ofReal (n-m) := by
    rw [← Real.volume_Icc]
    exact measure_mono (union_subset hwithin hmissing)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [measure_union hgap hmeas, ENNReal.toReal_add hfinite hgapFinite,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hmn)] at hreal

open Set MeasureTheory in
theorem material_gap_inside_span (S : Set ℝ) (m n a b : ℝ)
    (hwithin : S ⊆ Icc m n) (hgap : Disjoint S (Ioo a b))
    (hma : m ≤ a) (hab : a ≤ b) (hbn : b ≤ n) :
    (volume S).toReal+(b-a) ≤ n-m := by
  have hmn := hma.trans (hab.trans hbn)
  have hgapSpan : Ioo a b ⊆ Icc m n := fun _ hx =>
    ⟨hma.trans hx.1.le,hx.2.le.trans hbn⟩
  simpa only [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using
    material_missing_inside_span S (Ioo a b) m n hmn hwithin hgapSpan measurableSet_Ioo hgap

open Set MeasureTheory in
/-- All disjoint certified gaps between the first and last occupied pieces
increase the required span of the same material line. -/
theorem material_disjoint_gaps_inside_span {ι : Type*} (I : Finset ι) (S : Set ℝ)
    (G : ι → Set ℝ) (m n : ℝ) (hmn : m ≤ n) (hwithin : S ⊆ Icc m n)
    (hspan : ∀ i ∈ I, G i ⊆ Icc m n) (hmeas : ∀ i ∈ I, MeasurableSet (G i))
    (hgap : ∀ i ∈ I, Disjoint S (G i)) (hsep : (↑I : Set ι).PairwiseDisjoint G) :
    (volume S).toReal + ∑ i ∈ I, (volume (G i)).toReal ≤ n-m := by
  classical
  have hfin i (hi : i ∈ I) : volume (G i) ≠ ⊤ := by
    apply ne_of_lt ((measure_mono (hspan i hi)).trans_lt ?_)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have h := material_missing_inside_span S (⋃ i ∈ I, G i) m n hmn hwithin
    (iUnion₂_subset hspan) (MeasurableSet.biUnion I.countable_toSet hmeas)
    (Set.disjoint_iUnion₂_right.mpr hgap)
  rwa [measure_biUnion_finset hsep hmeas, ENNReal.toReal_sum hfin] at h

open Set MeasureTheory in
theorem clipped_interval_length (S : Set ℝ) (l r a b : ℝ)
    (hwithin : S ⊆ Icc l r) (hgap : Disjoint S (Ioo a b)) :
    (volume S).toReal ≤ max 0 (min r a-l)+max 0 (r-max l b) := by
  have hsub : S ⊆ Icc l (min r a) ∪ Icc (max l b) r := by
    intro x hx
    have hbounds := hwithin hx
    by_cases ha : x ≤ a
    · exact Or.inl ⟨hbounds.1,le_min hbounds.2 ha⟩
    · have hb : b ≤ x := by
        by_contra! hh
        exact Set.disjoint_left.1 hgap hx ⟨lt_of_not_ge ha,hh⟩
      exact Or.inr ⟨max_le hbounds.1 hb,hbounds.2⟩
  have hub : volume S ≤ ENNReal.ofReal (min r a-l)+ENNReal.ofReal (r-max l b) := by
    calc
      _ ≤ volume (Icc l (min r a) ∪ Icc (max l b) r) := measure_mono hsub
      _ ≤ _ := by
        simpa only [Real.volume_Icc] using
          (measure_union_le (μ := volume) (Icc l (min r a)) (Icc (max l b) r))
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) hub
  simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', max_comm] using hreal

open Set MeasureTheory in
theorem overlapping_material_gaps (S : Set ℝ) (m n a b c d : ℝ)
    (hwithin : S ⊆ Icc m n) (h₁ : Disjoint S (Ioo a b)) (h₂ : Disjoint S (Ioo c d))
    (hab : m ≤ a ∧ a ≤ b ∧ b ≤ n) (hcd : m ≤ c ∧ c ≤ d ∧ d ≤ n)
    (hbudget : n-m-(volume S).toReal < (b-a)+(d-c)) :
    b-c ≤ n-m-(volume S).toReal ∧ d-a ≤ n-m-(volume S).toReal := by
  have hgapSpan (l r : ℝ) (hl : m ≤ l) (hr : r ≤ n) : Ioo l r ⊆ Icc m n :=
    fun _ hx => ⟨hl.trans hx.1.le,hx.2.le.trans hr⟩
  have hmn := hab.1.trans (hab.2.1.trans hab.2.2)
  have hgap := material_missing_inside_span S (Ioo a b ∪ Ioo c d) m n hmn hwithin
    (union_subset (hgapSpan a b hab.1 hab.2.2) (hgapSpan c d hcd.1 hcd.2.2))
    (measurableSet_Ioo.union measurableSet_Ioo) (disjoint_union_right.2 ⟨h₁,h₂⟩)
  have hsplit : ¬ Disjoint (Ioo a b) (Ioo c d) := by
    intro hsep
    rw [measure_union hsep measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.2.1),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hcd.2.1)] at hgap
    linarith only [hgap,hbudget]
  obtain ⟨x,hx₁,hx₂⟩ := Set.not_disjoint_iff.1 hsplit
  have hmerge := Set.Ioo_union_Ioo' (hx₂.1.trans hx₁.2) (hx₁.1.trans hx₂.2)
  rw [hmerge,Real.volume_Ioo,ENNReal.toReal_ofReal
    (sub_nonneg.mpr ((min_le_left a c).trans (hab.2.1.trans (le_max_left b d))))] at hgap
  constructor
  · linarith only [hgap,le_max_left b d,min_le_right a c]
  · linarith only [hgap,le_max_right b d,min_le_left a c]

theorem upper_support_couples_crossing_and_z (x y A q τ ζ weight : ℝ)
    (hx : x ≤ 1) (hy : 5 ≤ y) (hA : 0 ≤ A) (hq : weight*q ≤ 1)
    (hτ : τ=y-1-A*x) (hζ : ζ=1-q*(y-3)) :
    4-A+weight*(1-2*q) ≤ τ+weight*ζ := by
  have ha := mul_nonneg hA (sub_nonneg.mpr hx)
  have hyq := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hy)
  rw [hτ,hζ]
  nlinarith only [ha,hyq]

theorem upper_support_crossing_z_min (x y A q τ ζ weight : ℝ)
    (hx : x ≤ 1) (hy : 5 ≤ y ∧ y ≤ 6) (hA : 0 ≤ A)
    (hτ : τ=y-1-A*x) (hζ : ζ=1-q*(y-3)) :
    min (4-A+weight*(1-2*q)) (5-A+weight*(1-3*q)) ≤ τ+weight*ζ := by
  by_cases hs : weight*q ≤ 1
  · exact (min_le_left _ _).trans
      (upper_support_couples_crossing_and_z x y A q τ ζ weight hx hy.1 hA hs hτ hζ)
  · have hsign := (lt_of_not_ge hs).le
    apply (min_le_right _ _).trans
    have ha := mul_nonneg hA (sub_nonneg.mpr hx)
    have ht := mul_nonneg (sub_nonneg.mpr hsign) (sub_nonneg.mpr hy.2)
    rw [hτ,hζ]
    nlinarith only [ha,ht]

theorem lower_support_crossing_z_max (y z q τ ζ weight : ℝ)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : z ≤ 1) (hw : 0 ≤ weight)
    (hτ : τ=y-1) (hζ : ζ=z-q*(y-3)) :
    τ+weight*ζ ≤ max (-1+weight*(1+3*q)) (weight*(1+2*q)) := by
  have hdepth := mul_le_mul_of_nonneg_left hz hw
  rw [hτ,hζ]
  by_cases hs : weight*q ≤ 1
  · apply le_trans _ (le_max_right _ _)
    have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hy.2)
    nlinarith only [hdepth,h]
  · have hsign := (lt_of_not_ge hs).le
    apply le_trans _ (le_max_left _ _)
    have h := mul_nonneg (sub_nonneg.mpr hsign) hy.1
    nlinarith only [hdepth,h]

theorem horizontal_normalization_intercept (u k p hx hz y : ℝ) (hu : u ≠ 0) (hk : k ≠ 0) :
    (hz-(p/k)*(y-3))+(p/k)*(y-1-(k/u)*(1-hx))
      = hz+(p/u)*(hx-1)+2*p/k := by
  field_simp [hu,hk]
  ring

theorem overlapping_gap_center_difference (j₁ j₂ g₁ g₂ G : ℝ)
    (h₁ : (j₁+g₁/2)-(j₂-g₂/2) ≤ G)
    (h₂ : (j₂+g₂/2)-(j₁-g₁/2) ≤ G) :
    |j₁-j₂| ≤ G-(g₁+g₂)/2 := by
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem low_polar_orientation_constants :
    (335/1000 : ℝ)^2 < (1-(22/25)^2)/2 ∧
    (1-(43/50 : ℝ)^2)/2 < (361/1000)^2 ∧
    1-(22/25 : ℝ)^2 = 225600/1000000 ∧
    1-(43/50 : ℝ)^2 = 260400/1000000 := by
  norm_num

theorem paired_diagonal_span_difference (c u span d₁ d₂ : ℝ)
    (h₁ : span ≤ d₁ ∧ d₁ ≤ span+2*c-u)
    (h₂ : span ≤ d₂ ∧ d₂ ≤ span+2*c-u) :
    |d₁-d₂| ≤ 2*c-u := by
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem near_axis_crossed_constants :
    (1001/10000 : ℝ)^2+(9949/10000)^2 < 1 ∧
    (101/100 : ℝ) < (201/200)^2 ∧
    (1-(1/10 : ℝ)/(9949/10000))/(201/200) > 179/200 ∧
    (141422/100000 : ℝ)^2 > 2 ∧
    (141422/100000 : ℝ)/(9949/10000) < 711/500 ∧
    (711/500 : ℝ)+(711/500)^2/(2*(179/200))-(711/500)^3/(12*(179/200)^2)
        = 902161593/400512500 ∧
    (902161593/400512500 : ℝ) < 1127/500 := by
  norm_num

theorem ideal_diagonal_gap_constants :
    (707/500 : ℝ)^2 < 2 ∧
    2*(707/500 : ℝ)-2/3-1/10^6 > 2 ∧
    (3/200 : ℝ)^3 > 3/10^6 ∧
    (1/50 : ℝ)^3 > 6/10^6 ∧
    (16/3 : ℝ) < (7/3)^2 ∧
    (11/3 : ℝ)-167/100 < 707/500+4/3 ∧
    (707/500 : ℝ)-4/3-7/100 = 16/1500 ∧
    (16/1500 : ℝ)/2500 > 1/10^6 := by
  norm_num

theorem near_parallel_slab_constants :
    (9999/10000 : ℝ)^2 < 1-(1/100)^2 ∧
    (9999/10000 : ℝ)^2*(1+(1/100)^2) < 1 ∧
    (14144/10000 : ℝ)^2*(1-(1/100)^2) > 2 ∧
    (101/9999 : ℝ) < 11/1000 ∧
    (1/10000+1/100 : ℝ)/2+(13/100)*(100/9999)*(101/100)/2 < 7/1000 ∧
    (1 : ℝ)+7/1000 < 101/100 ∧
    37*(13/100 : ℝ)^2 < 1 := by
  norm_num

theorem parallel_projection_constants :
    (177/250 : ℝ)^2 > 1/2 ∧
    (2/9999 : ℝ)*(177/250) < 1/5000 ∧
    (1/100+(13/100)*(100/9999) : ℝ)*(177/250) < 41/5000 ∧
    (1/2 : ℝ)+177/250+41/5000 < 61/50 := by
  norm_num

theorem signed_short_triple_constants :
    (99/100 : ℝ)^2+(13/100)^2 < 1 ∧
    (89/100 : ℝ)^2*(1+(1/2)^2) < 1 ∧
    (9/20 : ℝ)^2*(1+(1/2)^2) > (1/2)^2 ∧
    (15/17 : ℝ)*((99/100)*(103/100)-(13/100)*(9/20)*(3/10))+
      (8/17)*(89/100)*(3/10) > 1 ∧
    (8/17 : ℝ)*((99/100)*(177/100)-(13/100)*(9/20)*(3/10))+
      (15/17)*(89/100)*(3/10) > 1 ∧
    (177/100 : ℝ)^2+(3/10)^2 < 9 ∧
    (103/100 : ℝ)^2+(3/10)^2 < 9 ∧
    (14/5 : ℝ)^2 < 9 ∧
    ((17/10 : ℝ)-29/20)*(72/25-14/5) = 1/50 := by
  norm_num

theorem projected_elbow_width_constants :
    (99979/100000 : ℝ)^2+(1/50)^2 < 1 ∧
    (99968/100000 : ℝ)^2*(1+(1/40)^2) < 1 ∧
    (6 : ℝ)*(1-99979/100000)+(1/50)*(1+1/40) = 2176/100000 ∧
    (1 : ℝ)-99968/100000+1/40 = 2532/100000 ∧
    (2176/100000 : ℝ)^2+(2532/100000)^2 < (334/10000)^2 ∧
    (1/50 : ℝ)/(99979/100000) < 21/1000 ∧
    (9997/10000 : ℝ)^2+(21/1000)^2 < 1 ∧
    (9999/10000 : ℝ)^2 < (1+9997/10000)/2 ∧
    ((1 : ℝ)+334/10000)/(9999/10000) < 646/625 ∧
    (111/50 : ℝ)*(646/625)^2 < 593/250 := by
  norm_num

theorem sheared_elbow_width_constants :
    (99919/100000 : ℝ)^2+(1/25)^2 < 1 ∧
    (99919/100000 : ℝ)^2*(1+(1/25)^2) < 1 ∧
    (2499/2500 : ℝ)-99919/100000 = 41/100000 ∧
    (1 : ℝ)-2499/2500 < 41/100000 ∧
    (6 : ℝ)*(41/100000)+1/625+1/50 = 2406/100000 ∧
    (41/100000 : ℝ)+1/50 = 2041/100000 ∧
    (2406/100000 : ℝ)^2+(2041/100000)^2 < (316/10000)^2 ∧
    (1/25 : ℝ)/(99919/100000) < 41/1000 ∧
    (9991/10000 : ℝ)^2+(41/1000)^2 < 1 ∧
    (9997/10000 : ℝ)^2 < (1+9991/10000)/2 ∧
    ((1 : ℝ)+316/10000)/(9997/10000) < 129/125 ∧
    (111/50 : ℝ)*(129/125)^2/(2499/2500)^2 < 2367/1000 := by
  norm_num

theorem wider_polar_sector_constants :
    (331/400 : ℝ)^2+2*(1/6)^2 < 1 ∧
    (69/731 : ℝ)^2*2*(1+(33/40)^2) < (1-33/40)^2 := by
  norm_num

theorem end_band_polar_sector_constants :
    (43/50 : ℝ)^2+2*(1/6)^2 < 1 ∧
    (1-43/50 : ℝ)/(1+43/50) = 7/93 ∧
    (7/93 : ℝ)^2*2*(1+(171/200)^2) < (1-171/200)^2 := by
  norm_num

/-- A strict cutoff on the integer integrals gives one full lattice step. -/
theorem strict_volume_lattice_margin (c : ℤ) (hc : c < 23700000000) :
    (c : ℝ)/10000000000 ≤ 23699999999/10000000000 := by
  have h : c ≤ 23699999999 := by omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

#print axioms common_end_determinant
#print axioms slab_norm_lower
#print axioms flat_part_bound
#print axioms slab_endpoint_diamond
#print axioms diagonal_gradient_sum
#print axioms square_midpoint_and_half_difference
#print axioms half_difference_corner_strip
#print axioms missing_length_half_difference
#print axioms common_end_loss_hexagon
#print axioms endpoint_and_span_intervals
#print axioms bridge_polar_angle_identity
#print axioms bridge_core_area_margin
#print axioms endpoint_support_budget
#print axioms diagonal_midline_span
#print axioms paired_end_half_difference
#print axioms paired_end_secant_constants
#print axioms marked_slab_gradient_factor
#print axioms marked_slab_half_difference
#print axioms swept_slab_half_difference
#print axioms swept_slab_endpoint_width
#print axioms swept_slab_unit_width
#print axioms swept_direction_attained
#print axioms perpendicular_slab_unit_width
#print axioms near_perpendicular_companion_width
#print axioms centered_strip_integral_growth
#print axioms near_orthogonal_slab_constants
#print axioms near_bisector_projected_margin
#print axioms averaged_bisector_constants
#print axioms two_slab_normal_mixture_identity
#print axioms bisector_normal_cap_constants
#print axioms high_ratio_pitch_sign_constants
#print axioms reflected_high_ratio_width_constants
#print axioms signed_arc_chord_bound
#print axioms weighted_wing_chord_square
#print axioms wing_mass_chord_constants
#print axioms signed_wing_mass_constants
#print axioms companion_width_derivative_numerator
#print axioms high_layer_companion_constants
#print axioms low_inclination_positive_quadrant
#print axioms three_wall_deficit_sample
#print axioms three_wall_deficit_uniform_constants
#print axioms positive_boundary_wing_chord_sample
#print axioms positive_boundary_opposed_marks_margin
#print axioms wall_support_midpoint_height
#print axioms fixed_wall_gap_radii
#print axioms moved_wall_deficit_budget
#print axioms paired_yaw_internal_gap
#print axioms paired_yaw_gap_test_failure
#print axioms crossing_x_height_interval
#print axioms slab_height_interval_positive_slope
#print axioms corridor_line_decomposition
#print axioms both_wings_line_cutoff
#print axioms material_missing_inside_span
#print axioms material_gap_inside_span
#print axioms clipped_interval_length
#print axioms overlapping_material_gaps
#print axioms upper_support_couples_crossing_and_z
#print axioms upper_support_crossing_z_min
#print axioms lower_support_crossing_z_max
#print axioms horizontal_normalization_intercept
#print axioms overlapping_gap_center_difference
#print axioms low_polar_orientation_constants
#print axioms paired_diagonal_span_difference
#print axioms near_axis_crossed_constants
#print axioms ideal_diagonal_gap_constants
#print axioms near_parallel_slab_constants
#print axioms parallel_projection_constants
#print axioms signed_short_triple_constants
#print axioms projected_elbow_width_constants
#print axioms sheared_elbow_width_constants
#print axioms wider_polar_sector_constants

theorem containing_slab_polar_column_constants :
    1-(43/50 : ℝ)^2 < (13/25)^2 ∧
    (4/25 : ℝ)*(13/25) < (9/191)*(1+43/50-(4/25)^2) ∧
    (43/50 : ℝ)^2 < 1-2*(4/25)^2 := by
  norm_num

/-- Keeping the pitch of the containing slab in the polar-sector test. -/
theorem containing_slab_pitch_sector_margin (p e k r : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 4/25) (he : 0 ≤ e) (hk : 43/50 ≤ k)
    (hnorm : p^2+e^2+k^2=1) (hsector : r+(14/25)*p<1) :
    (1+r)*p*e < (1-r)*(1+k-p^2) := by
  have hk2 : (43/50 : ℝ)^2 ≤ k^2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).2 hk
  have hp2 : p^2 ≤ (4/25 : ℝ)^2 := (sq_le_sq₀ hp (by norm_num)).2 hp'
  have he' : e < 511/1000 := by
    apply (sq_lt_sq₀ he (by norm_num)).1
    nlinarith only [hnorm, hk2, sq_nonneg p]
  have hd : 0 < 1+k-p^2 := by linarith
  have he'' : e ≤ (7/25)*(1+k-p^2) := by linarith
  have hr' : r ≤ 1 := by linarith
  calc
    (1+r)*p*e ≤ 2*p*e := by
      have h := mul_le_mul_of_nonneg_right (show 1+r ≤ (2 : ℝ) by linarith)
        (mul_nonneg hp he)
      simpa only [mul_assoc] using h
    _ ≤ (14/25)*p*(1+k-p^2) := by
      have h := mul_le_mul_of_nonneg_left he'' (show 0 ≤ 2*p by linarith)
      linarith only [h]
    _ < (1-r)*(1+k-p^2) :=
      mul_lt_mul_of_pos_right (by linarith) hd

theorem bridge_boundary_angle_constants :
    0 < 1-(28/625 : ℝ)*(28/597) ∧
    (28/625 : ℝ)+(28/597) < (1/10)*(1-(28/625)*(28/597)) := by
  norm_num

/-- The far marked endpoint, evaluated in the boundary pose, combines the
outer wall with the length that has to be in the square tube. -/
theorem one_wing_companion_width (q U c u a b : ℝ)
    (ha₀ : q*(u-U) ≤ a) (ha₁ : a ≤ 1+q*(2*c-u))
    (hb₀ : q*(u-U) ≤ b) (hb₁ : b ≤ 1+q*(2*c-u)) :
    |a-b| ≤ 1+q*(2*c+U-2*u) := by
  apply abs_le.mpr
  constructor <;> linarith only [ha₀, ha₁, hb₀, hb₁]

/-- The horizontal differences of the two opposite wall supports are
nonnegative in world coordinates. -/
theorem ordered_wall_chord_reach (a b c x y z : ℝ)
    (hb : 0 ≤ b) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 4 ≤ y)
    (hz : 0 ≤ z ∧ z ≤ 1) (hwidth : a*x+b*y+c*z ≤ 1) :
    4*b ≤ 1+max 0 (-a)+max 0 (-c) := by
  have lower (v t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) : -max 0 (-v) ≤ v*t := by
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left (by linarith : -v ≤ 0), neg_zero]
      exact mul_nonneg hv ht.1
    · rw [max_eq_right (by linarith : 0 ≤ -v), neg_neg]
      simpa only [mul_one] using mul_le_mul_of_nonpos_left ht.2 hv
  linarith only [hwidth, lower a x hx, lower c z hz, mul_le_mul_of_nonneg_left hy hb]

theorem ordered_wall_chord_tilt (d k x y W : ℝ)
    (hk : 0 ≤ k) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 4 ≤ y)
    (h : |k*x-d*y| ≤ W) :
    -W ≤ 4*d ∧ 4*d ≤ W+k := by
  have hW := (abs_nonneg (k*x-d*y)).trans h
  have habs := abs_le.mp h
  rcases le_total 0 d with hd | hd
  · constructor
    · linarith
    · have hdy := mul_le_mul_of_nonneg_left hy hd
      have hkx := mul_le_mul_of_nonneg_left hx.2 hk
      linarith only [habs.1, hdy, hkx]
  · constructor
    · have hdy := mul_le_mul_of_nonneg_left hy (neg_nonneg.mpr hd)
      have hkx := mul_nonneg hk hx.1
      linarith only [habs.2, hdy, hkx]
    · linarith

/-- One rational ordered boundary frame gives a marked intercept above 18/5. -/
theorem ordered_wall_window_sample :
    let a : ℝ := 79928/170153+(629/621)*(-1271038200/1987557193)
        -(100/621)*(1209613065/1987557193)
    let b : ℝ := 149865/170153+(629/621)*(581719400/1987557193)
        -(100/621)*(-739918968/1987557193)
    let c : ℝ := 600/10009+(629/621)*(83115129/116915129)
        -(100/621)*(81926200/116915129)
    a < 0 ∧ 0 < b ∧ 0 < c ∧ a+4*b-629/621=11552862101/3156708483 ∧
    (18/5 : ℝ)<11552862101/3156708483 ∧
    (0 : ℝ) < 62108200/116915129 ∧ (62108200/116915129 : ℝ) ≤ 1 ∧
    (-1 : ℝ) ≤ -102944871/116915129 ∧ (-102944871/116915129 : ℝ) ≤ 1 := by
  norm_num

/-- Support bound for the same transverse midpoint in two marked windows. -/
theorem shared_window_midpoint_support
    (b₁ b₂ g₁₁ g₁₂ g₂₁ g₂₂ x y r₁ r₂ e₁ e₂ c₁ c₂ w₁ w₂ : ℝ)
    (hx : |x| ≤ r₁) (hy : |y| ≤ r₂)
    (he₁ : 0 ≤ e₁ ∧ e₁ ≤ c₁) (he₂ : 0 ≤ e₂ ∧ e₂ ≤ c₂)
    (h₁ : b₁ = 2*(g₁₁*x+g₁₂*y)-e₁) (h₂ : b₂ = 2*(g₂₁*x+g₂₂*y)-e₂) :
    w₁*b₁+w₂*b₂ ≤
      2*(r₁ * |w₁*g₁₁+w₂*g₂₁| + r₂ * |w₁*g₁₂+w₂*g₂₂|)
      +c₁*max 0 (-w₁)+c₂*max 0 (-w₂) := by
  have coordinate (g t r : ℝ) (ht : |t| ≤ r) : g*t ≤ r * |g| := calc
    _ ≤ |g*t| := le_abs_self _
    _ = |t| * |g| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  have loss (w e c : ℝ) (he : 0 ≤ e ∧ e ≤ c) : -w*e ≤ c*max 0 (-w) := calc
    _ ≤ max 0 (-w)*e := mul_le_mul_of_nonneg_right (le_max_right _ _) he.1
    _ = e*max 0 (-w) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right he.2 (le_max_left _ _)
  have hx' := coordinate (w₁*g₁₁+w₂*g₂₁) x r₁ hx
  have hy' := coordinate (w₁*g₁₂+w₂*g₂₂) y r₂ hy
  rw [h₁, h₂]
  linarith only [hx', hy', loss w₁ e₁ c₁ he₁, loss w₂ e₂ c₂ he₂]

theorem shared_window_sample_margin :
    let a : ℝ := 24/25
    let fx : ℝ := 49955/130117-a*(77680200/116915129)
    let fy : ℝ := 119892/130117+a*(26959400/116915129)
    let fz : ℝ := 600/10009+a*(83115129/116915129)
    fx < 0 ∧ 0 < fy ∧ 0 < fz ∧ fx+4*fy-a=127565542627/37997416925 ∧
    (10/3 : ℝ) < fx+4*fy-a-(12+8*a)/1000 := by
  norm_num

theorem shared_window_sample_separate_witnesses :
    let σ : ℝ := 529523/130117
    let u : ℝ := 30157400/116915129
    let v : ℝ := -926878968/1519896677
    let D : ℝ := 10/3
    let a : ℝ := 24/25
    let b : ℝ := 7/25
    let e := (D+a*(1-u)+b*(1+v)-σ)/2
    0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ e=4865456629/113992250775 ∧
    0 < e ∧ e < 1 ∧
    1 < D+a*(1-2*u)+b ∧ 1 < D+a+b*(1+2*v) ∧
    1 < D+a*(1-2*u)+b*(1+2*v) ∧ 1 < D+a+b ∧
    -1 < -b*u+a*v ∧ -b*u+a*v < 1 ∧ -1 < b*u+a*v ∧ b*u+a*v < 1 := by
  norm_num

/-- The gap above the mean intercept bound controls each contact defect. -/
theorem shared_window_defect_box
    (D D₀ ε η error fx fy fz x y z midpoint e₁ e₂ : ℝ)
    (hD : D ≤ D₀+ε) (herr : -η ≤ error)
    (hfx : fx ≤ 0) (hfy : 0 ≤ fy) (hfz : 0 ≤ fz)
    (hx : x ≤ 1) (hy : 4 ≤ y) (hz : 0 ≤ z)
    (hm : 0 ≤ midpoint) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hgap : D-D₀ = (-fx)*(1-x)+fy*(y-4)+fz*z+midpoint+(e₁+e₂)/2+error) :
    (-fx)*(1-x) ≤ ε+η ∧ fy*(y-4) ≤ ε+η ∧ fz*z ≤ ε+η ∧
    midpoint ≤ ε+η ∧ e₁+e₂ ≤ 2*(ε+η) := by
  have hx' := mul_nonneg (neg_nonneg.mpr hfx) (sub_nonneg.mpr hx)
  have hy' := mul_nonneg hfy (sub_nonneg.mpr hy)
  have hz' := mul_nonneg hfz hz
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [hD, herr, hgap, hx', hy', hz', hm, he₁, he₂]

theorem shared_window_imbalance_bound (d b y e₁ e₂ error τ η : ℝ)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he : e₁+e₂ ≤ 2*τ)
    (herr : |error| ≤ η) (hd : d = 2*b*y+(e₂-e₁)/2+error) :
    |d-2*b*y| ≤ τ+η := by
  rcases abs_le.mp herr with ⟨hlo,hhi⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The two fixed support points and a span ceiling bound both outer walls. -/
theorem ordered_witness_outer_envelope (L R a b c span : ℝ)
    (ha : L ≤ a ∧ a ≤ L+c) (hb : R-c ≤ b ∧ b ≤ R) (hs : R-L ≤ span) :
    max (a-c) (b-span) ≤ L ∧ R ≤ min (b+c) (a+span) ∧ b-a ≤ span := by
  rcases ha with ⟨hLa,haL⟩
  rcases hb with ⟨hRb,hbR⟩
  exact ⟨max_le (by linarith) (by linarith),
    le_min (by linarith) (by linarith),by linarith⟩

theorem ordered_witness_window_budget (L R a b c span : ℝ)
    (ha : L ≤ a ∧ a ≤ L+c) (hb : R-c ≤ b ∧ b ≤ R) (hs : R-L ≤ span) :
    0 ≤ a-L ∧ a-L ≤ c ∧ 0 ≤ R-b ∧ R-b ≤ c ∧
    (a-L)+(R-b) ≤ span-(b-a) := by
  rcases ha with ⟨hLa,haL⟩
  rcases hb with ⟨hRb,hbR⟩
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hLa,haL,hRb,hbR,hs]

/-- A transverse coordinate of the upper witness contracts a rotation entry. -/
theorem ordered_witness_rotation_entry (a t other low high otherLow otherHigh : ℝ)
    (ht : 0 < t) (hother : otherLow ≤ other ∧ other ≤ otherHigh)
    (hbound : low ≤ a*t+other ∧ a*t+other ≤ high) :
    (low-otherHigh)/t ≤ a ∧ a ≤ (high-otherLow)/t := by
  rcases hother with ⟨ho₁,ho₂⟩
  rcases hbound with ⟨hb₁,hb₂⟩
  exact ⟨(div_le_iff₀ ht).2 (by linarith), (le_div_iff₀ ht).2 (by linarith)⟩

theorem ordered_rotation_entry_square (a b c lo₁ hi₁ lo₂ hi₂ : ℝ)
    (hunit : a^2+b^2+c^2=1)
    (hb : lo₁ ≤ b^2 ∧ b^2 ≤ hi₁) (hc : lo₂ ≤ c^2 ∧ c^2 ≤ hi₂) :
    1-hi₁-hi₂ ≤ a^2 ∧ a^2 ≤ 1-lo₁-lo₂ := by
  rcases hb with ⟨hb₁,hb₂⟩
  rcases hc with ⟨hc₁,hc₂⟩
  constructor <;> linarith

theorem observed_diagonal_gradient_norms (k p x y : ℝ)
    (hk : k ≠ 0) (hunit : k^2+p^2=1) (hdir : x^2+y^2=1) :
    (x/k)^2+(y/k)^2-((-p*y)/k)^2-((p*x)/k)^2=1 ∧
      (x/k)*((-p*y)/k)+(y/k)*((p*x)/k)=0 := by
  constructor
  · calc
      _ = ((1-p^2)*(x^2+y^2))/k^2 := by field_simp; ring
      _ = 1 := by
        rw [hdir, show 1-p^2=k^2 by linarith, mul_one, div_self (pow_ne_zero _ hk)]
  · ring

theorem signed_station_coefficient_upper (a low high s : ℝ)
    (ha : low ≤ a ∧ a ≤ high) : a*s ≤ (if 0 ≤ s then high else low)*s := by
  by_cases hs : 0 ≤ s
  · simpa [hs] using mul_le_mul_of_nonneg_right ha.2 hs
  · simpa [hs] using mul_le_mul_of_nonpos_right ha.1 (le_of_lt (lt_of_not_ge hs))

theorem ordered_corner_span_dual (D c g₁ g₂ r₁ r₂ u v w level : ℝ)
    (hw : 0 ≤ w) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hrow : level ≤ r₁*u+r₂*v) (hspan : D+2*(g₁*u+g₂*v) ≤ 2*c) :
    D ≤ 2*c-2*w*level+|g₁-w*r₁|+|g₂-w*r₂| := by
  have coordinate (a t : ℝ) (ht : |t| ≤ 1/2) : -|a|/2 ≤ a*t := by
    have habs : |a*t| ≤ |a| * (1/2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ht (abs_nonneg a)
    linarith only [habs, neg_abs_le (a*t)]
  have hx := coordinate (g₁-w*r₁) u hu
  have hy := coordinate (g₂-w*r₂) v hv
  have hl := mul_le_mul_of_nonneg_left hrow hw
  linarith only [hx, hy, hl, hspan]

theorem chord_ellipse_complete_square (a b c t : ℝ) (ha : a ≠ 0) :
    a*t^2+2*b*t+c = a*(t+b/a)^2+c-b^2/a := by
  field_simp
  ring

theorem common_chord_ellipse_interval (a A c C m low high t r : ℝ)
    (ha : 0 ≤ a ∧ a ≤ A) (hc : c ≤ C) (hm : low ≤ m ∧ m ≤ high)
    (ht : high-r ≤ t ∧ t ≤ low+r) (hr : 0 ≤ r) (hcap : A*r^2+C ≤ 1) :
    a*(t-m)^2+c ≤ 1 := by
  have hd : |t-m| ≤ r := abs_le.mpr ⟨by linarith [hm.2, ht.1],
    by linarith [hm.1, ht.2]⟩
  have hsq : (t-m)^2 ≤ r^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) hr).2 hd
    simpa only [sq_abs] using hh
  have hA : 0 ≤ A := ha.1.trans ha.2
  calc
    _ ≤ A*(t-m)^2+C := add_le_add (mul_le_mul_of_nonneg_right ha.2 (sq_nonneg _)) hc
    _ ≤ A*r^2+C := add_le_add (mul_le_mul_of_nonneg_left hsq hA) le_rfl
    _ ≤ 1 := hcap

open scoped BigOperators in
theorem shared_defect_linear_support {ι : Type*} (indices : Finset ι)
    (weight defect : ι → ℝ) (cap τ : ℝ) (hcap : 0 ≤ cap)
    (hw : ∀ i ∈ indices, weight i ≤ cap)
    (hd : ∀ i ∈ indices, 0 ≤ defect i)
    (hbudget : (∑ i ∈ indices, defect i) ≤ τ) :
    (∑ i ∈ indices, weight i * defect i) ≤ cap*τ := calc
  _ ≤ ∑ i ∈ indices, cap * defect i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (hd i hi))
  _ = cap * (∑ i ∈ indices, defect i) := by rw [Finset.mul_sum]
  _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hcap

theorem near_axial_opposed_bridge_constants :
    (999/1000 : ℝ)^2 < 1-(1/50)^2 ∧
    (2*(14143/10000)+51/50+(51/50)/50+1/50)*(1000/999)
      +((1000/999 : ℝ)-(999/1000))/2 < 4*(39/40) := by
  norm_num

theorem narrow_crossed_axis_constants :
    1+(101/1000 : ℝ)^2 < (10051/10000)^2 ∧
    (99988/100000 : ℝ)^2 < 1-(15/1000)^2 ∧
    2*(1+(101/1000 : ℝ)^2) < (1422/1000)^2 ∧
    ((51/10000 : ℝ)+(10051/10000)*(15/1000))/2 < 101/10000 ∧
    (101/10000 : ℝ)+(101/1000)*(1015/1000)/2 < 614/10000 ∧
    2*(15448/10000 : ℝ)-2/3-23/10 < 123/1000 ∧
    (719/1000 : ℝ)^3 > 3*(123/1000) ∧
    (860/1000 : ℝ)^2 > 6*(123/1000) ∧
    (538/1000 : ℝ)^2*(1-2*(860/1000)/3) > 123/1000 := by
  norm_num

/-- The two opposite longitudinal differences bound the sum of the
spans of two material sections. The transverse term is squared. -/
theorem opposite_section_span_sum (lo₁ hi₁ lo₂ hi₂ radiusSq diameter : ℝ)
    (hrad : radiusSq ≤ diameter^2)
    (h₁ : (hi₁-lo₂)^2 + radiusSq ≤ diameter^2)
    (h₂ : (hi₂-lo₁)^2 + radiusSq ≤ diameter^2) :
    (hi₁-lo₁)+(hi₂-lo₂) ≤ 2*Real.sqrt (diameter^2-radiusSq) := by
  have hroot := Real.sq_sqrt (sub_nonneg.mpr hrad)
  have reach (x : ℝ) (hx : x^2+radiusSq ≤ diameter^2) :
      x ≤ Real.sqrt (diameter^2-radiusSq) := by
    by_contra! h
    have hpos := (Real.sqrt_nonneg _).trans h.le
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) hpos).2 h
    nlinarith only [hroot, hsq, hx]
  linarith only [reach (hi₁-lo₂) h₁, reach (hi₂-lo₁) h₂]

/-- The compulsory chord gap bounds the occupied length on every line. -/
theorem chord_section_lt_three {d : ℝ} (hd : 3 < d) :
    d * (1 - Real.sqrt ((d-3)/(d+1))) < 3 := by
  have hd₀ : 0 < d := by linarith
  have hd₁ : 0 < d+1 := by linarith
  have hf : 0 ≤ (d-3)/(d+1) := by positivity
  have hpos := mul_pos (sub_pos.mpr hd) (show 0 < 2*d+3 by linarith)
  have hd₂ : 0 < d^2 := by positivity
  have hsq : ((d-3)/d)^2 < (d-3)/(d+1) := by
    rw [div_pow]
    apply (div_lt_div_iff₀ hd₂ hd₁).2
    nlinarith only [hpos]
  rw [← Real.sq_sqrt hf] at hsq
  have hr := (sq_lt_sq₀ (div_nonneg (sub_nonneg.mpr hd.le) hd₀.le)
    (Real.sqrt_nonneg _)).1 hsq
  have hreach := (div_lt_iff₀ hd₀).1 hr
  nlinarith only [hreach]

/-- The central unit slab leaves two triangular ends of equal depth. -/
theorem centered_strip_triangles (e a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * ((e/2)^2/(2*a*b)) = e^2/(4*a*b) := by
  field_simp
  ring

theorem centered_pitch_sign_caps :
    (3/2 : ℝ)*(1/125)*(13/100)/(1+19617/20000) < 1/500 ∧
    (3/2 : ℝ)*(27/2000)*(1/6)/(1+19617/20000) < 1/500 ∧
    (50/49 : ℝ)*(1-19617/20000)*(1/5)/(1+19617/20000) < 1/500 ∧
    (5/7 : ℝ)*(13/1000)*(1/6)/(1+987/1000) < 4/5000 ∧
    (23078586244/10^10 : ℝ)+1/500 < 231/100 ∧
    (23078586244/10^10 : ℝ)+4/5000 < 2309/1000 := by
  norm_num

/-- In the unsaturated part of the angular gate, increasing the farther
endpoint increases the upper quotient as long as the product is small. -/
theorem gated_pitch_quotient_mono (a c b x y : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hprod : x*y ≤ b) :
    (a*x+b*c*x/(1+x))/(b+x) ≤ (a*y+b*c*y/(1+y))/(b+y) := by
  have hy := hx.trans hxy
  have hxx : 0 < 1+x := by linarith
  have hyy : 0 < 1+y := by linarith
  have hfactor :
      (a*y+b*c*y/(1+y))*(b+x)-(a*x+b*c*x/(1+x))*(b+y)
      = b*(y-x)*(a+c*(b-x*y)/((1+x)*(1+y))) := by
    field_simp [hxx.ne', hyy.ne']
    ring
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hb hx)
    (add_pos_of_pos_of_nonneg hb hy)).2
  apply sub_nonneg.mp
  rw [hfactor]
  have hz : 0 ≤ c*(b-x*y)/((1+x)*(1+y)) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr hprod))
      (mul_nonneg hxx.le hyy.le)
  exact mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hxy)) (add_nonneg ha hz)

theorem small_weight_product {x : ℝ} (hx : 0 ≤ x) (hmax : x ≤ 1/5) :
    x/(1+x)^2 ≤ 5/36 := by
  have hden : 0 < (1+x)^2 := by positivity
  apply (div_le_iff₀ hden).2
  have h := mul_nonneg (show 0 ≤ 1-5*x by linarith) (show 0 ≤ 5-x by linarith)
  nlinarith only [h]

theorem centered_near_bisector_loss_constants :
    (4/25 : ℝ)^2+(1/50)^2+(1/100+1/20)^2 < 4*(431/5000)^2 ∧
    (4/25 : ℝ)^2+(1/50)^2+(1/100+1/9)^2 < 4*(101/1000)^2 ∧
    (99/100 : ℝ)^2+(101/1000)^2 < 1 ∧
    (6/4 : ℝ)*(431/5000)^3/((99/100)*(99/50)^2) < 1/4000 ∧
    (6*5/36 : ℝ)*(101/1000)^3/((99/100)*(99/50)^2) < 1/4000 ∧
    (9279/4000 : ℝ)+1/4000 = 58/25 := by
  norm_num

theorem wider_gated_endpoint_constants :
    let b : ℝ := 19/1981
    let a : ℝ := (19/560)/(999/1000)
    let x : ℝ := 28/597
    let e : ℝ := 39/2461
    b < 1/100 ∧ x^2 < b ∧
    (999/1000)^2*(1+b^2) < 1-(19/560 : ℝ)^2 ∧
    a < 8/49 ∧ (a*x+b*(8/49))/(b+x) < 7/125 ∧
    (499/500)^2*(1+e^2) < 1-(39/700 : ℝ)^2 ∧
    (39/700 : ℝ)/(499/500) < 7/125 ∧
    (499/500 : ℝ)^2*(1+(1/12)^2) > 1 ∧
    (9279/4000 : ℝ)+(3/2)*(1/500)*(1/12)/(1+499/500) < 58/25 ∧
    (137/2500 : ℝ)/(49/50) < 7/125 ∧
    (137/2500 : ℝ)-(11/3)*(1/250) > 1/25 ∧
    (137/2500 : ℝ)-(11/3)*(1/800) > 1/20 := by
  norm_num

theorem gated_sweep_direction_constants :
    (697 : ℝ)^2+696^2 = 985^2 ∧
    (7809 : ℝ)^2+7760^2 = 11009^2 ∧
    (10528 : ℝ)^2+10335^2 = 14753^2 ∧
    (572 : ℝ)^2+555^2 = 797^2 ∧
    (1/1393 : ℝ) < 1/800 ∧ (49/15569 : ℝ) < 1/250 ∧
    (193/20863 : ℝ) < 19/1981 ∧ (193/20863 : ℝ) < 1/100 ∧
    (137/2500 : ℝ)-(11/3)*(193/20863) > 1/50 ∧
    (17/1127 : ℝ) < 39/2461 := by
  norm_num

end OrourkeSofa
