import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

namespace OrourkeSofa

open Set
open Topology

/-- For a unit direction `(a,b)` and a positive diagonal stretch with
eigenvalues `k` and `1`, the squared sine of the direction change is bounded
by `((1-k)/(1+k))^2`. -/
theorem positive_diagonal_stretch_sine_sq_bound
    (k a b : ℝ) (hk0 : 0<k) (hkLower : 7/9≤k) (hk1 : k≤1)
    (hnorm : a^2+b^2=1) :
    ((1-k)^2*(a*b)^2)/(k^2*a^2+b^2) ≤ ((1-k)/(1+k))^2 ∧
      (1-k)/(1+k)≤1/8 := by
  have hkSq : k^2≤1 := by nlinarith
  have hbSq : b^2=1-a^2 := by nlinarith
  have hidentity :
      (k^2*a^2+b^2)-(1+k)^2*a^2*b^2 = (1-(1+k)*a^2)^2 := by
    rw [hbSq]
    ring
  have hcore : (1+k)^2*a^2*b^2≤k^2*a^2+b^2 := by
    nlinarith [hidentity,sq_nonneg (1-(1+k)*a^2)]
  have hden : 0<k^2*a^2+b^2 := by
    have hdenLower : k^2≤k^2*a^2+b^2 := by nlinarith [hnorm,hkSq]
    nlinarith [hdenLower]
  have hscale : 0<(1+k)^2 := by positivity
  have hcross :
      (1-k)^2*(a*b)^2*(1+k)^2≤(1-k)^2*(k^2*a^2+b^2) := by
    have hmul := mul_le_mul_of_nonneg_left hcore (sq_nonneg (1-k))
    nlinarith [hmul]
  have hratio :
      ((1-k)^2*(a*b)^2)/(k^2*a^2+b^2)≤((1-k)/(1+k))^2 := by
    have hratioSq : ((1-k)/(1+k))^2=(1-k)^2/(1+k)^2 := by
      field_simp
    rw [hratioSq]
    apply (div_le_div_iff₀ hden hscale).2
    simpa [mul_assoc,mul_left_comm,mul_comm] using hcross
  have hratioUpper : (1-k)/(1+k)≤1/8 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<1+k)).2
    nlinarith [hkLower]
  exact ⟨hratio,hratioUpper⟩

/-- Unit directions with opposite dominant square axes, one of them at least
`5/2` times more aligned with its nearest axis, have a definite determinant
separation. -/
theorem unit_directions_x_major_y_minor_cross_bound
    (a b c d : ℝ) (hva : a^2+b^2=1) (hvc : c^2+d^2=1)
    (hax : b^2≤(4/25:ℝ)*a^2) (hcy : c^2≤d^2) :
    9/58≤(a*d-b*c)^2 := by
    have haLower : (25/29:ℝ)≤a^2 := by nlinarith [hva,hax]
    have hdLower : (1/2:ℝ)≤d^2 := by nlinarith [hvc,hcy]
    have hbAbs : |b|≤(2/5:ℝ)*|a| := by
      have hsq : |b|^2≤((2/5:ℝ)*|a|)^2 := by
        calc
          |b|^2 = b^2 := by rw [sq_abs]
          _ ≤ (4/25:ℝ)*a^2 := hax
          _ = (2/5:ℝ)^2*|a|^2 := by rw [← sq_abs]; norm_num
          _ = ((2/5:ℝ)*|a|)^2 := by rw [mul_pow]
      by_contra hnot
      have hgt : (2/5:ℝ) * |a| < |b| := lt_of_not_ge hnot
      have hsum : 0 < |b| + (2/5:ℝ) * |a| := by
        have ha0 : 0≤|a| := abs_nonneg a
        linarith [hgt,ha0]
      have hprod : 0 < (|b|-(2/5:ℝ) * |a|) * (|b|+(2/5:ℝ) * |a|) :=
        mul_pos (by linarith) hsum
      nlinarith [hsq,hprod]
    have hcAbs : |c|≤|d| := by
      have hsq : |c|^2≤|d|^2 := by simpa [sq_abs] using hcy
      by_contra hnot
      have hgt : |d| < |c| := lt_of_not_ge hnot
      have hsum : 0 < |c| + |d| := by linarith [hgt,abs_nonneg d]
      have hprod : 0 < (|c|-|d|) * (|c|+|d|) := mul_pos (by linarith) hsum
      nlinarith [hsq,hprod]
    have hprod : |b| * |c|≤(2/5:ℝ)*(|a| * |d|) := by
      calc
        |b| * |c|≤((2/5:ℝ) * |a|) * |c| :=
          mul_le_mul_of_nonneg_right hbAbs (abs_nonneg c)
        _ ≤ ((2/5:ℝ) * |a|) * |d| :=
          mul_le_mul_of_nonneg_left hcAbs (by positivity)
        _ = (2/5:ℝ) * (|a| * |d|) := by ring
    have hordered : |b*c|≤|a*d| := by
      rw [abs_mul,abs_mul]
      have hADnonneg : 0≤(|a| * |d|) := mul_nonneg (abs_nonneg a) (abs_nonneg d)
      nlinarith [hprod,hADnonneg]
    have htriangle := abs_sub_abs_le_abs_sub (a*d) (b*c)
    have hdetLower : (3/5:ℝ)*|a*d|≤|a*d-b*c| := by
      have htriangle' : |a| * |d| - |b| * |c|≤|a*d-b*c| := by
        simpa [abs_mul] using htriangle
      calc
        (3/5:ℝ) * |a * d| = (3/5:ℝ) * (|a| * |d|) := by rw [abs_mul]
        _ ≤ |a*d-b*c| := by linarith [htriangle',hprod]
    have hprodLower : (25/58:ℝ)≤(a*d)^2 := by
      have h1 := mul_nonneg (by nlinarith : 0≤a^2-25/29)
        (sq_nonneg d)
      have h2 := mul_nonneg (by norm_num : (0:ℝ)≤25/29)
        (by nlinarith : 0≤d^2-1/2)
      nlinarith [haLower,hdLower,h1,h2]
    have hdetSq : ((3/5:ℝ)*|a*d|)^2≤|a*d-b*c|^2 := by
      have hsum : 0≤|a*d-b*c|+(3/5:ℝ) * |a*d| := by positivity
      have hdiff : 0≤|a*d-b*c|-(3/5:ℝ) * |a*d| := by linarith
      have hprod := mul_nonneg hdiff hsum
      nlinarith [hprod]
    have hdetSqLower : (9/58:ℝ)≤((3/5:ℝ)*|a*d|)^2 := by
      have hmul := mul_le_mul_of_nonneg_left hprodLower (by norm_num : (0:ℝ)≤9/25)
      have hrew : (9/25:ℝ)*(a*d)^2=((3/5:ℝ)*|a*d|)^2 := by
        calc
          (9/25:ℝ)*(a*d)^2 = (3/5:ℝ)^2*(a*d)^2 := by norm_num
          _ = (3/5:ℝ)^2*|a*d|^2 := by rw [← sq_abs (a*d)]
          _ = ((3/5:ℝ)*|a*d|)^2 := by rw [mul_pow]
      rw [← hrew]
      norm_num at hmul ⊢
      nlinarith
    calc
      (9/58:ℝ)≤((3/5:ℝ)*|a*d|)^2 := hdetSqLower
      _ ≤ |a*d-b*c|^2 := hdetSq
      _ = (a*d-b*c)^2 := by rw [sq_abs]
theorem unit_directions_opposite_axes_cross_bound
    (a b c d : ℝ) (hva : a^2+b^2=1) (hvc : c^2+d^2=1)
    (hwrong :
      (b^2≤(4/25:ℝ)*a^2 ∧ c^2≤d^2) ∨
      (a^2≤(4/25:ℝ)*b^2 ∧ d^2≤c^2)) :
    9/58≤(a*d-b*c)^2 := by
  rcases hwrong with ⟨hax,hcy⟩ | ⟨hay,hdx⟩
  · exact unit_directions_x_major_y_minor_cross_bound a b c d hva hvc hax hcy
  · have hvaSwap : b^2+a^2=1 := by nlinarith [hva]
    have hvcSwap : d^2+c^2=1 := by nlinarith [hvc]
    have hswap := unit_directions_x_major_y_minor_cross_bound
      b a d c hvaSwap hvcSwap hay hdx
    nlinarith [hswap]

private theorem two_x_sector_unit_vectors_not_perpendicular
    (x1 y1 x2 y2 : ℝ)
    (hunit1 : x1^2+y1^2=1) (hunit2 : x2^2+y2^2=1)
    (hsector1 : y1^2≤(4/25:ℝ)*x1^2)
    (hsector2 : y2^2≤(4/25:ℝ)*x2^2)
    (horth : x1*x2+y1*y2=0) : False := by
  have hx1 : (25/29:ℝ)≤x1^2 := by nlinarith [hunit1,hsector1]
  have hx2 : (25/29:ℝ)≤x2^2 := by nlinarith [hunit2,hsector2]
  have hpositive : 0<(x1^2)*(x2^2) := by positivity
  have hproductEq : x1*x2=-y1*y2 := by linarith [horth]
  have hsquare : (x1*x2)^2=(-y1*y2)^2 := by rw [hproductEq]
  have hproduct : y1^2*y2^2≤(16/625:ℝ)*x1^2*x2^2 := by
    have hfirst := mul_le_mul_of_nonneg_right hsector1 (sq_nonneg y2)
    have hsecond := mul_le_mul_of_nonneg_left hsector2
      (mul_nonneg (by norm_num : (0:ℝ)≤4/25) (sq_nonneg x1))
    calc
      y1^2*y2^2≤(4/25*x1^2)*y2^2 := hfirst
      _≤(4/25*x1^2)*(4/25*x2^2) := hsecond
      _=(16/625:ℝ)*x1^2*x2^2 := by ring
  nlinarith [hsquare,hproduct,hpositive]

/-- Orthogonal projected slab normals that each lie within sector ratio `2/5`
must choose opposite nearest axes of the material square. -/
theorem orthogonal_square_sector_labels_opposite
    (x1 y1 x2 y2 : ℝ)
    (hunit1 : x1^2+y1^2=1) (hunit2 : x2^2+y2^2=1)
    (hsector1 : y1^2≤(4/25:ℝ)*x1^2 ∨ x1^2≤(4/25:ℝ)*y1^2)
    (hsector2 : y2^2≤(4/25:ℝ)*x2^2 ∨ x2^2≤(4/25:ℝ)*y2^2)
    (horth : x1*x2+y1*y2=0) :
    (x1^2>y1^2 ∧ y2^2>x2^2) ∨ (y1^2>x1^2 ∧ x2^2>y2^2) := by
  rcases hsector1 with hx1 | hy1 <;> rcases hsector2 with hx2 | hy2
  · exact False.elim <| two_x_sector_unit_vectors_not_perpendicular
      x1 y1 x2 y2 hunit1 hunit2 hx1 hx2 horth
  · left
    constructor <;> nlinarith [hunit1,hunit2,hx1,hy2]
  · right
    constructor <;> nlinarith [hunit1,hunit2,hy1,hx2]
  · exact False.elim <| two_x_sector_unit_vectors_not_perpendicular
      y1 x1 y2 x2 (by nlinarith [hunit1]) (by nlinarith [hunit2])
      hy1 hy2 (by nlinarith [horth])

/-- If two transverse directions lie in the same `2/5` square sector, their
inner product is separated from zero by the product of their lengths. -/
private theorem same_x_sector_inner_sq_lower
    (a b c d A B : ℝ)
    (hnorm1 : a^2+b^2=A) (hnorm2 : c^2+d^2=B)
    (hsector1 : b^2≤(4/25:ℝ)*a^2)
    (hsector2 : d^2≤(4/25:ℝ)*c^2) :
    (441/841:ℝ)*A*B≤(a*c+b*d)^2 := by
  have haLower : (25/29:ℝ)*A≤a^2 := by nlinarith [hnorm1,hsector1]
  have hcLower : (25/29:ℝ)*B≤c^2 := by nlinarith [hnorm2,hsector2]
  have hbAbs : |b|≤(2/5:ℝ)*|a| := by
    have hsq : |b|^2≤((2/5:ℝ)*|a|)^2 := by
      calc
        |b|^2=b^2 := by rw [sq_abs]
        _≤(4/25:ℝ)*a^2 := hsector1
        _=(2/5:ℝ)^2*|a|^2 := by rw [← sq_abs]; norm_num
        _=((2/5:ℝ)*|a|)^2 := by rw [mul_pow]
    by_contra hnot
    have hgt : (2/5:ℝ)*|a| < |b| := lt_of_not_ge hnot
    have hsum : 0 < |b|+(2/5:ℝ)*|a| := by
      have ha0 : 0≤|a| := abs_nonneg a
      linarith [hgt,ha0]
    have hprod : 0<(|b|-(2/5:ℝ)*|a|)*(|b|+(2/5:ℝ)*|a|) :=
      mul_pos (by linarith) hsum
    nlinarith [hsq,hprod]
  have hdAbs : |d|≤(2/5:ℝ)*|c| := by
    have hsq : |d|^2≤((2/5:ℝ)*|c|)^2 := by
      calc
        |d|^2=d^2 := by rw [sq_abs]
        _≤(4/25:ℝ)*c^2 := hsector2
        _=(2/5:ℝ)^2*|c|^2 := by rw [← sq_abs]; norm_num
        _=((2/5:ℝ)*|c|)^2 := by rw [mul_pow]
    by_contra hnot
    have hgt : (2/5:ℝ)*|c| < |d| := lt_of_not_ge hnot
    have hsum : 0 < |d|+(2/5:ℝ)*|c| := by
      have hc0 : 0≤|c| := abs_nonneg c
      linarith [hgt,hc0]
    have hprod : 0<(|d|-(2/5:ℝ)*|c|)*(|d|+(2/5:ℝ)*|c|) :=
      mul_pos (by linarith) hsum
    nlinarith [hsq,hprod]
  have hminor : |b*d|≤(4/25:ℝ)*|a*c| := by
    calc
      |b*d| = |b| * |d| := abs_mul b d
      _≤((2/5:ℝ)*|a|)*((2/5:ℝ)*|c|) :=
        mul_le_mul hbAbs hdAbs (abs_nonneg d) (by positivity)
      _=(4/25:ℝ)*|a*c| := by rw [abs_mul]; ring
  have hmajor : (25/29:ℝ)^2*A*B≤|a*c|^2 := by
    have hA : 0≤A := by rw [← hnorm1]; positivity
    have hA0 : 0≤(25/29:ℝ)*A := by positivity
    have hmul1 := mul_le_mul_of_nonneg_left hcLower hA0
    have hmul2 := mul_le_mul_of_nonneg_right haLower (sq_nonneg c)
    have hrewrite : (25/29:ℝ)^2*A*B≤a^2*c^2 := by
      calc
        (25/29:ℝ)^2*A*B=(25/29:ℝ)*A*((25/29:ℝ)*B) := by ring
        _≤(25/29:ℝ)*A*c^2 := hmul1
        _≤a^2*c^2 := hmul2
    simpa [sq_abs,mul_pow] using hrewrite
  have hsumAbs : |a*c+b*d|≥|a*c|-|b*d| := by
    have htriangle := abs_sub_abs_le_abs_sub (a*c) (-b*d)
    simpa [abs_neg] using htriangle
  have hscaled : (21/25:ℝ)*|a*c|≤|a*c+b*d| := by
    have habs : 0≤|a*c| := abs_nonneg _
    linarith [hsumAbs,hminor]
  have hscaledSq :
      (441/841:ℝ)*A*B≤((21/25:ℝ)*|a*c|)^2 := by
    have hcoef : (441/841:ℝ)=(21/25:ℝ)^2*(25/29:ℝ)^2 := by norm_num
    rw [hcoef]
    have hmul := mul_le_mul_of_nonneg_left hmajor (sq_nonneg (21/25:ℝ))
    rw [← mul_assoc, ← mul_assoc] at hmul
    nlinarith [hmul]
  have hscaledSq' :
      ((21/25:ℝ)*|a*c|)^2≤|a*c+b*d|^2 := by
    have hsum : 0≤|a*c+b*d|+(21/25:ℝ)*|a*c| := by positivity
    have hdiff : 0≤|a*c+b*d|-(21/25:ℝ)*|a*c| := by linarith [hscaled]
    nlinarith [mul_nonneg hdiff hsum]
  calc
    (441/841:ℝ)*A*B≤((21/25:ℝ)*|a*c|)^2 := hscaledSq
    _≤|a*c+b*d|^2 := hscaledSq'
    _=(a*c+b*d)^2 := by rw [sq_abs]

private theorem same_y_sector_inner_sq_lower
    (a b c d A B : ℝ)
    (hnorm1 : a^2+b^2=A) (hnorm2 : c^2+d^2=B)
    (hsector1 : a^2≤(4/25:ℝ)*b^2)
    (hsector2 : c^2≤(4/25:ℝ)*d^2) :
    (441/841:ℝ)*A*B≤(a*c+b*d)^2 := by
  have h := same_x_sector_inner_sq_lower b a d c A B
    (by nlinarith [hnorm1]) (by nlinarith [hnorm2]) hsector1 hsector2
  nlinarith [h]

/-- Cross-multiplied sector separation for two nearest-axis ratios. The
statement avoids square roots and applies to unnormalized projections. -/
private theorem same_x_sector_inner_sq_lower_two_ratios
    (a b c d A B r s : ℝ)
    (hnorm1 : a^2+b^2=A) (hnorm2 : c^2+d^2=B)
    (hsector1 : b^2≤r^2*a^2)
    (hsector2 : d^2≤s^2*c^2)
    (hr0 : 0≤r) (hs0 : 0≤s) (hrs : r*s<1) :
    (1-r*s)^2*A*B≤(1+r^2)*(1+s^2)*(a*c+b*d)^2 := by
  have hAupper : A≤(1+r^2)*a^2 := by nlinarith [hnorm1,hsector1]
  have hBupper : B≤(1+s^2)*c^2 := by nlinarith [hnorm2,hsector2]
  have habsB : |b|≤r*|a| := by
    have hsq : |b|^2≤(r*|a|)^2 := by
      calc
        |b|^2=b^2 := by rw [sq_abs]
        _≤r^2*a^2 := hsector1
        _=r^2*|a|^2 := by rw [sq_abs]
        _=(r*|a|)^2 := by rw [mul_pow]
    by_contra hnot
    have hgt : r*|a| < |b| := lt_of_not_ge hnot
    have hsum : 0 < |b|+r*|a| := by
      have ha0 : 0≤|a| := abs_nonneg a
      nlinarith [hr0,hgt,ha0]
    have hprod : 0<(|b|-r*|a|)*(|b|+r*|a|) :=
      mul_pos (by linarith) hsum
    nlinarith [hsq,hprod]
  have habsD : |d|≤s*|c| := by
    have hsq : |d|^2≤(s*|c|)^2 := by
      calc
        |d|^2=d^2 := by rw [sq_abs]
        _≤s^2*c^2 := hsector2
        _=s^2*|c|^2 := by rw [sq_abs]
        _=(s*|c|)^2 := by rw [mul_pow]
    by_contra hnot
    have hgt : s*|c| < |d| := lt_of_not_ge hnot
    have hsum : 0 < |d|+s*|c| := by
      have hc0 : 0≤|c| := abs_nonneg c
      nlinarith [hs0,hgt,hc0]
    have hprod : 0<(|d|-s*|c|)*(|d|+s*|c|) :=
      mul_pos (by linarith) hsum
    nlinarith [hsq,hprod]
  have hminor : |b*d|≤r*s*|a*c| := by
    calc
      |b*d| = |b| * |d| := abs_mul b d
      _≤(r*|a|)*(s*|c|) :=
        mul_le_mul habsB habsD (abs_nonneg d) (by positivity)
      _=r*s*|a*c| := by rw [abs_mul]; ring
  have hsumAbs : |a*c+b*d|≥|a*c|-|b*d| := by
    have htriangle := abs_sub_abs_le_abs_sub (a*c) (-b*d)
    simpa [abs_neg] using htriangle
  have hscaled : (1-r*s)*|a*c|≤|a*c+b*d| := by
    have hac0 : 0≤|a*c| := abs_nonneg _
    nlinarith [hsumAbs,hminor,hac0,hrs]
  have hscaledSq :
      (1-r*s)^2*|a*c|^2≤|a*c+b*d|^2 := by
    have hleft0 : 0≤(1-r*s)*|a*c| := by positivity
    have hsum : 0≤|a*c+b*d|+(1-r*s)*|a*c| := by positivity
    have hdiff : 0≤|a*c+b*d|-(1-r*s)*|a*c| := by linarith [hscaled]
    nlinarith [mul_nonneg hdiff hsum]
  have hA0 : 0≤A := by rw [← hnorm1]; positivity
  have hmajor : A*B≤(1+r^2)*(1+s^2)*|a*c|^2 := by
    have hstep1 := mul_le_mul_of_nonneg_left hBupper hA0
    have hfactor0 : 0≤(1+s^2)*c^2 := by positivity
    have hstep2 := mul_le_mul_of_nonneg_right hAupper hfactor0
    calc
      A*B≤A*((1+s^2)*c^2) := hstep1
      _≤((1+r^2)*a^2)*((1+s^2)*c^2) := hstep2
      _=(1+r^2)*(1+s^2)*|a*c|^2 := by rw [sq_abs,mul_pow]; ring
  have hfactor0 : 0≤(1-r*s)^2 := sq_nonneg _
  have hfactor1 : 0≤(1+r^2)*(1+s^2) := by positivity
  have hmajorScaled := mul_le_mul_of_nonneg_left hmajor hfactor0
  have hinnerScaled := mul_le_mul_of_nonneg_left hscaledSq hfactor1
  calc
    (1-r*s)^2*A*B≤(1-r*s)^2*((1+r^2)*(1+s^2)*|a*c|^2) := by nlinarith [hmajorScaled]
    _=(1+r^2)*(1+s^2)*((1-r*s)^2*|a*c|^2) := by ring
    _≤(1+r^2)*(1+s^2)*|a*c+b*d|^2 := hinnerScaled
    _=(1+r^2)*(1+s^2)*(a*c+b*d)^2 := by rw [sq_abs]

private theorem same_y_sector_inner_sq_lower_two_ratios
    (a b c d A B r s : ℝ)
    (hnorm1 : a^2+b^2=A) (hnorm2 : c^2+d^2=B)
    (hsector1 : a^2≤r^2*b^2)
    (hsector2 : c^2≤s^2*d^2)
    (hr0 : 0≤r) (hs0 : 0≤s) (hrs : r*s<1) :
    (1-r*s)^2*A*B≤(1+r^2)*(1+s^2)*(a*c+b*d)^2 := by
  have h := same_x_sector_inner_sq_lower_two_ratios b a d c A B r s
    (by nlinarith [hnorm1]) (by nlinarith [hnorm2]) hsector1 hsector2 hr0 hs0 hrs
  nlinarith [h]

/-- A tangent error strictly below the angular margin of a square sector
gives a strict determinant margin. -/
theorem tangent_bound_below_square_sector_margin (r t : ℝ)
    (hr0 : 0≤r) (hr1 : r<1) (ht0 : 0≤t)
    (ht : (1+r)*t<1-r) :
    2*(1+r^2)*(t^2/(1+t^2))<(1-r)^2 := by
  have hright : 0<1-r := by linarith
  have hleft : 0≤(1+r)*t := by positivity
  have hsum : 0<(1-r)+(1+r)*t := by positivity
  have hdiff : 0<(1-r)-(1+r)*t := by linarith
  have hprod := mul_pos hdiff hsum
  have hsq : ((1+r)*t)^2<(1-r)^2 := by nlinarith [hprod]
  have hcrossMult : 2*(1+r^2)*t^2<(1-r)^2*(1+t^2) := by
    nlinarith [hsq]
  have hden : 0<1+t^2 := by positivity
  have hdiv : (2*(1+r^2)*t^2)/(1+t^2)<(1-r)^2 :=
    (div_lt_iff₀ hden).2 hcrossMult
  calc
    2*(1+r^2)*(t^2/(1+t^2))=(2*(1+r^2)*t^2)/(1+t^2) := by ring
    _<(1-r)^2 := hdiv

/-- The compatible pitch and bridge inclination bounds put the actual polar
column tangent strictly below the `91/100` sector margin. -/
theorem containing_slab_tangent_below_square_sector_margin
    (p e k : ℝ)
    (hp0 : 0≤p) (hp4 : p≤4/25)
    (he0 : 0≤e) (heSq : e^2≤1-k^2)
    (hk : 43/50≤k) :
    0≤p*e/(1+k-p^2) ∧
      (1+91/100)*(p*e/(1+k-p^2))<1-91/100 := by
  have hpSq : p^2≤(4/25:ℝ)^2 := by nlinarith [hp0,hp4]
  have hkSq : (43/50:ℝ)^2≤k^2 := by
    nlinarith [sq_nonneg (k-43/50)]
  have heBound : e≤13/25 := by
    have heSqBound : e^2≤1-(43/50:ℝ)^2 := by nlinarith [heSq,hkSq]
    have heSqStrict : e^2<(13/25:ℝ)^2 := by norm_num at heSqBound ⊢; linarith
    by_contra hnot
    have hge : 13/25<e := lt_of_not_ge hnot
    have hsum : 0≤e+13/25 := by positivity
    have hprod : 0≤(e-13/25)*(e+13/25) :=
      mul_nonneg (by linarith) hsum
    nlinarith [heSqStrict,hprod]
  have hdenLower : 1+43/50-(4/25:ℝ)^2≤1+k-p^2 := by
    nlinarith [hk,hpSq]
  have hden : 0<1+k-p^2 := by
    have hbase : (0:ℝ)<1+43/50-(4/25:ℝ)^2 := by norm_num
    linarith
  have hpe : p*e≤(4/25:ℝ)*(13/25) :=
    mul_le_mul hp4 heBound he0 (by norm_num)
  have hconstant :
      (4/25:ℝ)*(13/25)<(9/191)*(1+43/50-(4/25)^2) := by norm_num
  have hnum : p*e<(9/191:ℝ)*(1+k-p^2) := by
    calc
      p*e≤(4/25:ℝ)*(13/25) := hpe
      _<(9/191:ℝ)*(1+43/50-(4/25)^2) := hconstant
      _≤(9/191:ℝ)*(1+k-p^2) := by
        exact mul_le_mul_of_nonneg_left hdenLower (by norm_num)
  have ht : p*e/(1+k-p^2)<9/191 := (div_lt_iff₀ hden).2 hnum
  have ht0 : 0≤p*e/(1+k-p^2) :=
    div_nonneg (mul_nonneg hp0 he0) (le_of_lt hden)
  refine ⟨ht0,?_⟩
  calc
    (1+91/100:ℝ)*(p*e/(1+k-p^2))=(191/100)*(p*e/(1+k-p^2)) := by norm_num
    _<(191/100)*(9/191) := mul_lt_mul_of_pos_left ht (by norm_num)
    _=1-91/100 := by norm_num

/-- The positive polar stretch sends a coordinate column to a vector whose
angle with the corresponding polar column has the stated tangent. -/
theorem polar_stretch_column_tangent_identity
    (p e k : ℝ) (hden : 1+k≠0) (hdiag : 1+k-p^2≠0) :
    ((1-p^2/(1+k))*0-(-p*e/(1+k))*1)^2=
      (p*e/(1+k-p^2))^2*((1-p^2/(1+k))*1+(-p*e/(1+k))*0)^2 := by
  have hcross :
      (1-p^2/(1+k))*0-(-p*e/(1+k))*1=p*e/(1+k) := by ring
  have hdot :
      (1-p^2/(1+k))*1+(-p*e/(1+k))*0=(1+k-p^2)/(1+k) := by
    field_simp [hden]
    ring
  have hratio : p*e/(1+k)=
      (p*e/(1+k-p^2))*((1+k-p^2)/(1+k)) := by
    field_simp [hden,hdiag]
  rw [hcross,hdot,hratio]
  ring

/-- A nonzero reference vector and a unit polar direction have the same
dominant square axis when their tangent deviation is smaller than the angular
margin of the reference sector. This also rules out a bisector direction. -/
theorem dominant_square_axis_preserved_of_tangent_margin
    (vx vz wx wz r t : ℝ)
    (hwunit : wx^2+wz^2=1)
    (hnonzero : 0<vx^2+vz^2)
    (hr0 : 0≤r) (hr1 : r<1) (ht0 : 0≤t)
    (hrefSector : vz^2≤r^2*vx^2 ∨ vx^2≤r^2*vz^2)
    (htMargin : (1+r)*t<1-r)
    (htangent : (vx*wz-vz*wx)^2≤t^2*(vx*wx+vz*wz)^2) :
    (vx^2>vz^2 ∧ wx^2>wz^2) ∨ (vz^2>vx^2 ∧ wz^2>wx^2) := by
  let det : ℝ := vx*wz-vz*wx
  let dot : ℝ := vx*wx+vz*wz
  have hidentity : dot^2+det^2=vx^2+vz^2 := by
    dsimp [dot,det]
    calc
      (vx*wx+vz*wz)^2+(vx*wz-vz*wx)^2=
          (vx^2+vz^2)*(wx^2+wz^2) := by ring
      _=vx^2+vz^2 := by rw [hwunit]; ring
  have htangent' : det^2≤t^2*dot^2 := by simpa [det,dot] using htangent
  have hdetScaled : (1+t^2)*det^2≤t^2*(vx^2+vz^2) := by
    nlinarith [hidentity,htangent']
  have hdetFraction : det^2≤(t^2*(vx^2+vz^2))/(1+t^2) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1+t^2)).2
    nlinarith [hdetScaled]
  have hsectorMargin := tangent_bound_below_square_sector_margin r t hr0 hr1 ht0 htMargin
  have hmarginScaled := mul_lt_mul_of_pos_right hsectorMargin hnonzero
  have hdetScaled' := mul_le_mul_of_nonneg_left hdetFraction
    (by positivity : (0:ℝ)≤2*(1+r^2))
  have hmarginIdentity :
      (2*(1+r^2)*(t^2/(1+t^2)))*(vx^2+vz^2)=
        2*(1+r^2)*((t^2*(vx^2+vz^2))/(1+t^2)) := by ring
  have hrs : r*(1:ℝ)<1 := by simpa using hr1
  have hs0 : 0≤(1:ℝ) := by norm_num
  rcases hrefSector with hxSector | hzSector
  · have hvxPos : 0<vx^2 := by
      by_contra hnot
      have hvxZero : vx^2=0 := by nlinarith [sq_nonneg vx]
      nlinarith [hnonzero,hxSector,sq_nonneg vz]
    have hrSq : r^2<1 := by nlinarith [sq_nonneg r]
    have hprod : r^2*vx^2<vx^2 := by
      simpa using mul_lt_mul_of_pos_right hrSq hvxPos
    have hvx : vz^2<vx^2 := lt_of_le_of_lt hxSector hprod
    by_cases hwx : wx^2>wz^2
    · exact Or.inl ⟨hvx,hwx⟩
    · have hpolarY : wx^2≤wz^2 := le_of_not_gt hwx
      have hpolarYSq : (-wx)^2≤(1:ℝ)^2*wz^2 := by nlinarith only [hpolarY]
      have hpolarNorm : wz^2+(-wx)^2=1 := by
        calc
          wz^2+(-wx)^2=wx^2+wz^2 := by ring
          _=1 := by linarith only [hwunit]
      have hsectorDot := same_x_sector_inner_sq_lower_two_ratios
        vx vz wz (-wx) (vx^2+vz^2) 1 r 1
        (by rfl) hpolarNorm hxSector hpolarYSq hr0
        hs0 hrs
      have hdetEq : (vx*wz+vz*(-wx))^2=det^2 := by dsimp [det]; ring
      have hsectorLower : (1-r)^2*(vx^2+vz^2)≤2*(1+r^2)*det^2 := by
        rw [hdetEq] at hsectorDot
        convert hsectorDot using 1 <;> ring
      have hupper : 2*(1+r^2)*det^2<(1-r)^2*(vx^2+vz^2) := by
        calc
          2*(1+r^2)*det^2≤
              2*(1+r^2)*((t^2*(vx^2+vz^2))/(1+t^2)) := hdetScaled'
          _=(2*(1+r^2)*(t^2/(1+t^2)))*(vx^2+vz^2) := hmarginIdentity.symm
          _<(1-r)^2*(vx^2+vz^2) := hmarginScaled
      linarith [hsectorLower,hupper]
  · have hvzPos : 0<vz^2 := by
      by_contra hnot
      have hvzZero : vz^2=0 := by nlinarith [sq_nonneg vz]
      nlinarith [hnonzero,hzSector,sq_nonneg vx]
    have hrSq : r^2<1 := by nlinarith [sq_nonneg r]
    have hprod : r^2*vz^2<vz^2 := by
      simpa using mul_lt_mul_of_pos_right hrSq hvzPos
    have hvz : vx^2<vz^2 := lt_of_le_of_lt hzSector hprod
    by_cases hwz : wz^2>wx^2
    · exact Or.inr ⟨hvz,hwz⟩
    · have hpolarX : wz^2≤wx^2 := le_of_not_gt hwz
      have hpolarXSq : (-wz)^2≤(1:ℝ)^2*wx^2 := by nlinarith only [hpolarX]
      have hpolarNorm : (-wz)^2+wx^2=1 := by
        calc
          (-wz)^2+wx^2=wx^2+wz^2 := by ring
          _=1 := by linarith only [hwunit]
      have hsectorDot := same_y_sector_inner_sq_lower_two_ratios
        vx vz (-wz) wx (vx^2+vz^2) 1 r 1
        (by rfl) hpolarNorm hzSector hpolarXSq hr0
        hs0 hrs
      have hdetEq : (vx*(-wz)+vz*wx)^2=det^2 := by dsimp [det]; ring
      have hsectorLower : (1-r)^2*(vx^2+vz^2)≤2*(1+r^2)*det^2 := by
        rw [hdetEq] at hsectorDot
        convert hsectorDot using 1 <;> ring
      have hupper : 2*(1+r^2)*det^2<(1-r)^2*(vx^2+vz^2) := by
        calc
          2*(1+r^2)*det^2≤
              2*(1+r^2)*((t^2*(vx^2+vz^2))/(1+t^2)) := hdetScaled'
          _=(2*(1+r^2)*(t^2/(1+t^2)))*(vx^2+vz^2) := hmarginIdentity.symm
          _<(1-r)^2*(vx^2+vz^2) := hmarginScaled
      linarith [hsectorLower,hupper]

/-- At a containing slab, the compatible pitch and bridge inclination bounds
make the dominant axis of its stretched material normal agree with the polar
column, provided the stretched normal lies in the `91/100` sector. -/
theorem containing_slab_polar_column_sector_label_matches
    (p e k : ℝ)
    (hp0 : 0≤p) (hp4 : p≤4/25)
    (he0 : 0≤e) (heSq : e^2≤1-k^2)
    (hk : 43/50≤k)
    (hsector :
      (p*e/(1+k))^2≤(91/100:ℝ)^2*(1-p^2/(1+k))^2 ∨
      (1-p^2/(1+k))^2≤(91/100:ℝ)^2*(p*e/(1+k))^2) :
    (1-p^2/(1+k))^2>(p*e/(1+k))^2 := by
  have hpSq : p^2≤(4/25:ℝ)^2 := by nlinarith [hp0,hp4]
  have hden : 0<1+k := by linarith
  have hdiag : 0<1+k-p^2 := by nlinarith [hk,hpSq]
  have hdiagEq : 1-p^2/(1+k)=(1+k-p^2)/(1+k) := by
    field_simp [ne_of_gt hden]
  let vx : ℝ := 1-p^2/(1+k)
  let vz : ℝ := -p*e/(1+k)
  let t : ℝ := p*e/(1+k-p^2)
  have hvxPos : 0<vx := by
    dsimp [vx]
    rw [hdiagEq]
    exact div_pos hdiag hden
  have hnonzero : 0<vx^2+vz^2 := by positivity
  have hVzSq : vz^2=(p*e/(1+k))^2 := by dsimp [vz]; ring
  have hVxSq : vx^2=(1-p^2/(1+k))^2 := rfl
  have hsectorV :
      vz^2≤(91/100:ℝ)^2*vx^2 ∨ vx^2≤(91/100:ℝ)^2*vz^2 := by
    rcases hsector with hleft | hright
    · left
      rw [hVzSq,hVxSq]
      exact hleft
    · right
      rw [hVzSq,hVxSq]
      exact hright
  have htBounds := containing_slab_tangent_below_square_sector_margin
    p e k hp0 hp4 he0 heSq hk
  have ht0 : 0≤t := by simpa [t] using htBounds.1
  have htMargin : (1+(91/100:ℝ))*t<1-91/100 := by
    simpa [t] using htBounds.2
  have hwunit : (1:ℝ)^2+0^2=1 := by norm_num
  have htangent : (vx*0-vz*1)^2≤t^2*(vx*1+vz*0)^2 := by
    have htangentEq := polar_stretch_column_tangent_identity p e k
      (ne_of_gt hden) (ne_of_gt hdiag)
    simpa [vx,vz,t] using htangentEq.le
  have hlabels := dominant_square_axis_preserved_of_tangent_margin
    vx vz 1 0 (91/100:ℝ) t hwunit hnonzero (by norm_num) (by norm_num)
    ht0 hsectorV htMargin htangent
  rcases hlabels with ⟨hsame,_⟩ | ⟨_,hopposite⟩
  · rw [hVxSq,hVzSq] at hsame
    exact hsame
  · norm_num at hopposite

/-- At an overlap of two compatible coordinate slabs, their projected slab
normals must label opposite axes even with the wider `91/100` sector. The
individual `4/25` pitch bounds control the nonzero longitudinal components of
the orthogonal three-dimensional rows. -/
theorem small_pitch_spatial_rows_projected_sector_labels_opposite
    (a b x1 y1 x2 y2 : ℝ)
    (hnorm1 : a^2+x1^2+y1^2=1)
    (hnorm2 : b^2+x2^2+y2^2=1)
    (horth : a*b+x1*x2+y1*y2=0)
    (hpitch1 : a^2≤(4/25:ℝ)^2)
    (hpitch2 : b^2≤(4/25:ℝ)^2)
    (hsector1 : y1^2≤(91/100:ℝ)^2*x1^2 ∨ x1^2≤(91/100:ℝ)^2*y1^2)
    (hsector2 : y2^2≤(91/100:ℝ)^2*x2^2 ∨ x2^2≤(91/100:ℝ)^2*y2^2) :
    (x1^2>y1^2 ∧ y2^2>x2^2) ∨ (y1^2>x1^2 ∧ x2^2>y2^2) := by
  have hnorm1' : x1^2+y1^2=1-a^2 := by nlinarith [hnorm1]
  have hnorm2' : x2^2+y2^2=1-b^2 := by nlinarith [hnorm2]
  have hcrossLinear : x1*x2+y1*y2=-(a*b) := by linarith [horth]
  have hcross : (x1*x2+y1*y2)^2=(a*b)^2 := by rw [hcrossLinear]; ring
  have hprodUpper : a^2*b^2≤(16/625:ℝ)^2 := by
    have hmul := mul_le_mul hpitch1 hpitch2 (sq_nonneg b) (by positivity)
    nlinarith [hmul]
  have htransverseLower : (609/625:ℝ)^2≤(1-a^2)*(1-b^2) := by
    nlinarith [hpitch1,hpitch2]
  have hgap :
      ((1-(91/100:ℝ)^2)^2)*(609/625)^2 >
        (1+(91/100:ℝ)^2)^2*(16/625)^2 := by norm_num
  have hsameX :
      ¬(y1^2≤(91/100:ℝ)^2*x1^2 ∧ y2^2≤(91/100:ℝ)^2*x2^2) := by
    intro hsame
    have hsectorDot := same_x_sector_inner_sq_lower_two_ratios
      x1 y1 x2 y2 (1-a^2) (1-b^2) (91/100:ℝ)
      (91/100:ℝ) hnorm1' hnorm2' hsame.1 hsame.2
      (by norm_num) (by norm_num) (by norm_num)
    have hdotUpper : (x1*x2+y1*y2)^2≤(16/625:ℝ)^2 := by
      rw [hcross]
      nlinarith [hprodUpper]
    nlinarith [hsectorDot,htransverseLower,hgap,hdotUpper]
  have hsameY :
      ¬(x1^2≤(91/100:ℝ)^2*y1^2 ∧ x2^2≤(91/100:ℝ)^2*y2^2) := by
    intro hsame
    have hsectorDot := same_y_sector_inner_sq_lower_two_ratios
      x1 y1 x2 y2 (1-a^2) (1-b^2) (91/100:ℝ)
      (91/100:ℝ) hnorm1' hnorm2' hsame.1 hsame.2
      (by norm_num) (by norm_num) (by norm_num)
    have hdotUpper : (x1*x2+y1*y2)^2≤(16/625:ℝ)^2 := by
      rw [hcross]
      nlinarith [hprodUpper]
    nlinarith [hsectorDot,htransverseLower,hgap,hdotUpper]
  rcases hsector1 with h1x | h1y <;> rcases hsector2 with h2x | h2y
  · exact False.elim (hsameX ⟨h1x,h2x⟩)
  · left
    constructor <;> nlinarith [h1x,h2y]
  · right
    constructor <;> nlinarith [h1y,h2x]
  · exact False.elim (hsameY ⟨h1y,h2y⟩)

/-- The label convention for an `x`-slab uses the axis perpendicular to its
normal, while the `z`-slab uses its normal's axis. Opposite row axes therefore
give exactly the overlap equality required by the closed-cover label proof. -/
theorem perpendicular_and_parallel_square_labels_agree
    (x1 y1 x2 y2 : ℝ)
    (haxes :
      (x1^2>y1^2 ∧ y2^2>x2^2) ∨ (y1^2>x1^2 ∧ x2^2>y2^2)) :
    (if x1^2>y1^2 then false else true)=
      (if x2^2>y2^2 then true else false) := by
  rcases haxes with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have h2le : x2^2≤y2^2 := le_of_lt h2
    simp [h1,h2le]
  · have h1le : x1^2≤y1^2 := le_of_lt h1
    simp [h1le,h2]

/-- The spatial-row estimate supplies the actual overlap label equality for
two compatible slabs, including the nonzero material-longitudinal components
discarded by planar projection. -/
theorem small_pitch_spatial_rows_overlap_labels_agree
    (a b x1 y1 x2 y2 : ℝ)
    (hnorm1 : a^2+x1^2+y1^2=1)
    (hnorm2 : b^2+x2^2+y2^2=1)
    (horth : a*b+x1*x2+y1*y2=0)
    (hpitch1 : a^2≤(4/25:ℝ)^2)
    (hpitch2 : b^2≤(4/25:ℝ)^2)
    (hsector1 : y1^2≤(91/100:ℝ)^2*x1^2 ∨ x1^2≤(91/100:ℝ)^2*y1^2)
    (hsector2 : y2^2≤(91/100:ℝ)^2*x2^2 ∨ x2^2≤(91/100:ℝ)^2*y2^2) :
    (if x1^2>y1^2 then false else true)=
      (if x2^2>y2^2 then true else false) := by
  exact perpendicular_and_parallel_square_labels_agree x1 y1 x2 y2
    (small_pitch_spatial_rows_projected_sector_labels_opposite
      a b x1 y1 x2 y2 hnorm1 hnorm2 horth hpitch1 hpitch2 hsector1 hsector2)

/-- The orthogonal world `x` and `z` slab normals, pulled back to a material
frame, have orthogonal three-dimensional rows. If the material longitudinal
axis has vertical component at least `7/9`, the transverse projections of
these rows cannot both lie in the same `2/5` square sector. This handles the
small longitudinal components discarded by planar projection. -/
theorem orthogonal_spatial_rows_projected_square_sector_labels_opposite
    (a b x1 y1 x2 y2 : ℝ)
    (hnorm1 : a^2+x1^2+y1^2=1)
    (hnorm2 : b^2+x2^2+y2^2=1)
    (horth : a*b+x1*x2+y1*y2=0)
    (hlong : a^2+b^2≤32/81)
    (hsector1 : y1^2≤(4/25:ℝ)*x1^2 ∨ x1^2≤(4/25:ℝ)*y1^2)
    (hsector2 : y2^2≤(4/25:ℝ)*x2^2 ∨ x2^2≤(4/25:ℝ)*y2^2) :
    (x1^2>y1^2 ∧ y2^2>x2^2) ∨ (y1^2>x1^2 ∧ x2^2>y2^2) := by
  have hnorm1' : x1^2+y1^2=1-a^2 := by nlinarith [hnorm1]
  have hnorm2' : x2^2+y2^2=1-b^2 := by nlinarith [hnorm2]
  have hcrossLinear : x1*x2+y1*y2=-(a*b) := by linarith [horth]
  have hcross : (x1*x2+y1*y2)^2=(a*b)^2 := by rw [hcrossLinear]; ring
  have hlongNonneg : 0≤a^2+b^2 := by positivity
  have hprodUpper : a^2*b^2≤(16/81:ℝ)^2 := by
    have hdiff := sq_nonneg (a^2-b^2)
    nlinarith [hlong,hlongNonneg]
  have htransverseLower : (49/81:ℝ)≤(1-a^2)*(1-b^2) := by
    have habNonneg : 0≤a^2*b^2 := by positivity
    nlinarith [hlong,habNonneg]
  have hgap : (256/6561:ℝ)<(441/841)*(49/81) := by norm_num
  have hsameX :
      ¬(y1^2≤(4/25:ℝ)*x1^2 ∧ y2^2≤(4/25:ℝ)*x2^2) := by
    intro hsame
    have hsectorDot := same_x_sector_inner_sq_lower
      x1 y1 x2 y2 (1-a^2) (1-b^2) hnorm1' hnorm2' hsame.1 hsame.2
    have hdotUpper : (x1*x2+y1*y2)^2≤(256/6561:ℝ) := by
      rw [hcross]
      nlinarith [hprodUpper]
    nlinarith [hsectorDot,htransverseLower,hgap,hdotUpper]
  have hsameY :
      ¬(x1^2≤(4/25:ℝ)*y1^2 ∧ x2^2≤(4/25:ℝ)*y2^2) := by
    intro hsame
    have hsectorDot := same_y_sector_inner_sq_lower
      x1 y1 x2 y2 (1-a^2) (1-b^2) hnorm1' hnorm2' hsame.1 hsame.2
    have hdotUpper : (x1*x2+y1*y2)^2≤(256/6561:ℝ) := by
      rw [hcross]
      nlinarith [hprodUpper]
    nlinarith [hsectorDot,htransverseLower,hgap,hdotUpper]
  rcases hsector1 with h1x | h1y <;> rcases hsector2 with h2x | h2y
  · exact False.elim (hsameX ⟨h1x,h2x⟩)
  · left
    constructor <;> nlinarith [h1x,h2y]
  · right
    constructor <;> nlinarith [h1y,h2x]
  · exact False.elim (hsameY ⟨h1y,h2y⟩)

/-- A vertical-component lower bound controls the total horizontal component
of the material longitudinal axis. -/
theorem longitudinal_horizontal_components_sq_le
    (a b c : ℝ) (hnorm : a^2+b^2+c^2=1)
    (hvertical : (7/9:ℝ)≤|c|) : a^2+b^2≤32/81 := by
  have hc : (7/9:ℝ)^2≤c^2 := by nlinarith [sq_abs c]
  nlinarith [hnorm,hc]

/-- A unit-direction perturbation with squared determinant at most `1/64`
cannot change the dominant square axis when the reference direction is within
ratio `2/5` of its nearest axis. -/
theorem dominant_square_axis_preserved_of_small_cross
    (vx vz wx wz : ℝ)
    (hvunit : vx^2+vz^2=1) (hwunit : wx^2+wz^2=1)
    (hpolarNoBisector : wx^2≠wz^2)
    (hrefSector : vz^2≤(4/25:ℝ)*vx^2 ∨ vx^2≤(4/25:ℝ)*vz^2)
    (hcross : (vx*wz-vz*wx)^2≤1/64) :
    (vx^2>vz^2 ∧ wx^2>wz^2) ∨ (vz^2>vx^2 ∧ wz^2>wx^2) := by
  have hgap : (1/64:ℝ)<9/58 := by norm_num
  rcases hrefSector with hxSector | hzSector
  · have hvx : vz^2<vx^2 := by nlinarith [hvunit,hxSector]
    by_cases hwx : wx^2>wz^2
    · exact Or.inl ⟨hvx,hwx⟩
    · have hpolarY : wx^2<wz^2 := by
        have hle : wx^2≤wz^2 := le_of_not_gt hwx
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exact False.elim (hpolarNoBisector heq)
      have hseparated := unit_directions_opposite_axes_cross_bound
        vx vz wx wz hvunit hwunit (Or.inl ⟨hxSector,le_of_lt hpolarY⟩)
      linarith
  · have hvz : vx^2<vz^2 := by nlinarith [hvunit,hzSector]
    by_cases hwz : wz^2>wx^2
    · exact Or.inr ⟨hvz,hwz⟩
    · have hpolarX : wz^2<wx^2 := by
        have hle : wz^2≤wx^2 := le_of_not_gt hwz
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exact False.elim (hpolarNoBisector heq.symm)
      have hseparated := unit_directions_opposite_axes_cross_bound
        vx vz wx wz hvunit hwunit (Or.inr ⟨hzSector,le_of_lt hpolarX⟩)
      linarith

/-- An orthogonal planar factor preserves the square of the determinant of two
directions. -/
theorem planar_orthogonal_factor_preserves_cross_sq
    (o00 o01 o10 o11 x1 x2 y1 y2 : ℝ)
    (hdetSq : (o00*o11-o01*o10)^2=1) :
    ((o00*x1+o01*x2)*(o10*y1+o11*y2)-
      (o10*x1+o11*x2)*(o00*y1+o01*y2))^2=(x1*y2-x2*y1)^2 := by
  have hcross :
      (o00*x1+o01*x2)*(o10*y1+o11*y2)-
        (o10*x1+o11*x2)*(o00*y1+o01*y2)=
      (o00*o11-o01*o10)*(x1*y2-x2*y1) := by ring
  rw [hcross,mul_pow,hdetSq]
  ring

/-- A continuous real-valued label that only takes the values zero and one
cannot switch between the endpoints when its local definitions agree on a
closed cover of the whole time interval. This is the pasting step in the
polar-bisector argument. -/
theorem closed_cover_labels_cannot_switch
    (A C H : Set ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C) (hHclosed : IsClosed H)
    (hcover : Set.Icc (0:ℝ) 1 ⊆ (A ∪ C) ∪ H)
    (labelA labelC labelH : ℝ → ℝ)
    (hcontA : ContinuousOn labelA A)
    (hcontC : ContinuousOn labelC C)
    (hcontH : ContinuousOn labelH H)
    (hvalueA : ∀ t ∈ A, labelA t=0 ∨ labelA t=1)
    (hvalueC : ∀ t ∈ C, labelC t=0 ∨ labelC t=1)
    (hvalueH : ∀ t ∈ H, labelH t=0 ∨ labelH t=1)
    (hAC : ∀ t, t∈A → t∈C → labelA t=labelC t)
    (hAH : ∀ t, t∈A → t∈H → labelA t=labelH t)
    (hCH : ∀ t, t∈C → t∈H → labelC t=labelH t)
    (hstart : (0:ℝ)∈A) (hfinish : (1:ℝ)∈C)
    (hstartLabel : labelA 0=0) (hfinishLabel : labelC 1=1) : False := by
  classical
  let label : ℝ → ℝ := fun t =>
    if t ∈ A then labelA t else if t ∈ C then labelC t else labelH t
  have hlabelA : ∀ t ∈ A, label t=labelA t := by
    intro t ht
    simp [label,ht]
  have hlabelC : ∀ t ∈ C, label t=labelC t := by
    intro t ht
    by_cases ha : t∈A
    · simp [label,ha,hAC t ha ht]
    · simp [label,ha,ht]
  have hlabelH : ∀ t ∈ H, label t=labelH t := by
    intro t ht
    by_cases ha : t∈A
    · simp [label,ha,hAH t ha ht]
    · by_cases hc : t∈C
      · simp [label,ha,hc,hCH t hc ht]
      · simp [label,ha,hc]
  have hcontA' : ContinuousOn label A := hcontA.congr hlabelA
  have hcontC' : ContinuousOn label C := hcontC.congr hlabelC
  have hcontH' : ContinuousOn label H := hcontH.congr hlabelH
  have hcontAC : ContinuousOn label (A ∪ C) :=
    hcontA'.union_of_isClosed hcontC' hAclosed hCclosed
  have hcontAll : ContinuousOn label ((A ∪ C) ∪ H) :=
    hcontAC.union_of_isClosed hcontH' (hAclosed.union hCclosed) hHclosed
  have hcontInterval : ContinuousOn label (Set.Icc (0:ℝ) 1) := hcontAll.mono hcover
  have hlabelStart : label 0=0 := by rw [hlabelA 0 hstart,hstartLabel]
  have hlabelFinish : label 1=1 := by rw [hlabelC 1 hfinish,hfinishLabel]
  have hmidmem : (1/2:ℝ) ∈ Set.Icc (label 0) (label 1) := by
    rw [hlabelStart,hlabelFinish]
    norm_num
  have hmidImage : (1/2:ℝ) ∈ label '' Set.Icc (0:ℝ) 1 :=
    (intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hcontInterval) hmidmem
  rcases hmidImage with ⟨t,ht,hmid⟩
  have hvalue : label t=0 ∨ label t=1 := by
    rcases hcover ht with hAC' | hH'
    · rcases hAC' with hA' | hC'
      · rw [hlabelA t hA']
        exact hvalueA t hA'
      · rw [hlabelC t hC']
        exact hvalueC t hC'
    · rw [hlabelH t hH']
      exact hvalueH t hH'
  rcases hvalue with hzero | hone
  · rw [hzero] at hmid
    norm_num at hmid
  · rw [hone] at hmid
    norm_num at hmid

/-- Continuous real labels on three closed sets paste to a continuous label on
their union when they agree on every overlap. -/
theorem continuous_pasting_three_closed_labels
    (A C H : Set ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C) (hHclosed : IsClosed H)
    (labelA labelC labelH : ℝ → ℝ)
    (hcontA : ContinuousOn labelA A)
    (hcontC : ContinuousOn labelC C)
    (hcontH : ContinuousOn labelH H)
    (hAC : ∀ t, t∈A → t∈C → labelA t=labelC t)
    (hAH : ∀ t, t∈A → t∈H → labelA t=labelH t)
    (hCH : ∀ t, t∈C → t∈H → labelC t=labelH t) :
    ∃ label : ℝ → ℝ,
      ContinuousOn label ((A∪C)∪H) ∧
      (∀ t∈A, label t=labelA t) ∧
      (∀ t∈C, label t=labelC t) ∧
      (∀ t∈H, label t=labelH t) := by
  classical
  let label : ℝ → ℝ := fun t =>
    if t∈A then labelA t else if t∈C then labelC t else labelH t
  have hlabelA : ∀ t∈A, label t=labelA t := by
    intro t ht
    simp [label,ht]
  have hlabelC : ∀ t∈C, label t=labelC t := by
    intro t ht
    by_cases ha : t∈A
    · simp [label,ha,hAC t ha ht]
    · simp [label,ha,ht]
  have hlabelH : ∀ t∈H, label t=labelH t := by
    intro t ht
    by_cases ha : t∈A
    · simp [label,ha,hAH t ha ht]
    · by_cases hc : t∈C
      · simp [label,ha,hc,hCH t hc ht]
      · simp [label,ha,hc]
  have hcontA' : ContinuousOn label A := hcontA.congr hlabelA
  have hcontC' : ContinuousOn label C := hcontC.congr hlabelC
  have hcontH' : ContinuousOn label H := hcontH.congr hlabelH
  have hcontAC : ContinuousOn label (A∪C) :=
    hcontA'.union_of_isClosed hcontC' hAclosed hCclosed
  have hcontAll : ContinuousOn label ((A∪C)∪H) :=
    hcontAC.union_of_isClosed hcontH' (hAclosed.union hCclosed) hHclosed
  exact ⟨label,hcontAll,hlabelA,hlabelC,hlabelH⟩

/-- The dominant square coordinate of a projected polar column. -/
noncomputable def polarDominantCoordinateLabel (v : ℝ → ℝ × ℝ) : ℝ → Bool :=
  {t | (v t).1^2>(v t).2^2}.boolIndicator

/-- If the projected polar column avoids both square diagonals, its dominant
coordinate gives a continuous two-valued label on the simultaneous-wing set.
If that label agrees with the two slab labels on overlaps, different endpoint
labels force an actual diagonal direction. -/
theorem continuous_polar_column_hits_square_bisector
    (A C H : Set ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C) (hHclosed : IsClosed H)
    (hcover : Set.Icc (0:ℝ) 1 ⊆ (A ∪ C) ∪ H)
    (v : ℝ → ℝ × ℝ) (hv : ContinuousOn v H)
    (labelA labelC : ℝ → Bool)
    (hcontA : ContinuousOn labelA A) (hcontC : ContinuousOn labelC C)
    (hAC : ∀ t, t∈A → t∈C → labelA t=labelC t)
    (hApolar : ∀ t, t∈A → t∈H →
      labelA t=polarDominantCoordinateLabel v t)
    (hCpolar : ∀ t, t∈C → t∈H →
      labelC t=polarDominantCoordinateLabel v t)
    (hstart : (0:ℝ)∈A) (hfinish : (1:ℝ)∈C)
    (hAstart : labelA 0=false) (hCfinish : labelC 1=true) :
    ∃ t ∈ H, (v t).1^2=(v t).2^2 := by
  classical
  by_contra hNoBisector
  have hNoDiagonal : ∀ t ∈ H, (v t).1^2≠(v t).2^2 := by
    intro t ht heq
    exact hNoBisector ⟨t,ht,heq⟩
  let difference : ℝ → ℝ := fun t => (v t).1^2-(v t).2^2
  have hDifference : ContinuousOn difference H := by
    have hpoly : Continuous (fun q : ℝ×ℝ => q.1^2-q.2^2) := by
      exact (continuous_fst.pow 2).sub (continuous_snd.pow 2)
    exact hpoly.comp_continuousOn hv
  have hDifferenceNeZero : ∀ t ∈ H, difference t≠0 := by
    intro t ht hz
    have heq : (v t).1^2=(v t).2^2 := by
      dsimp [difference] at hz
      linarith
    exact hNoDiagonal t ht heq
  let positive : Set ℝ := {t | 0<difference t}
  let positiveOnH : Set H := (Subtype.val : H → ℝ) ⁻¹' positive
  have hDifferenceRestrict : Continuous (fun t : H => difference t.1) :=
    (continuousOn_iff_continuous_domRestrict).mp hDifference
  have hPositiveOpen : IsOpen positiveOnH := by
    change IsOpen ((fun t : H => difference t.1) ⁻¹' Set.Ioi 0)
    exact isOpen_Ioi.preimage hDifferenceRestrict
  have hNegativeOpen : IsOpen (positiveOnHᶜ) := by
    have hset : positiveOnHᶜ =
        (fun t : H => difference t.1) ⁻¹' Set.Iio 0 := by
      ext t
      simp only [positiveOnH, positive, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_Iio]
      have hnz := hDifferenceNeZero t.1 t.2
      constructor
      · intro hnot
        have hle : difference t.1≤0 := le_of_not_gt hnot
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exact False.elim (hnz heq)
      · intro hlt
        linarith
    rw [hset]
    exact isOpen_Iio.preimage hDifferenceRestrict
  have hPositiveClopen : IsClopen positiveOnH := by
    refine ⟨?_,hPositiveOpen⟩
    simpa only [compl_compl] using hNegativeOpen.isClosed_compl
  let dominant : ℝ → Bool := polarDominantCoordinateLabel v
  have hdominantContinuous : ContinuousOn dominant H := by
    simpa [dominant,polarDominantCoordinateLabel,positive,difference] using
      (continuousOn_boolIndicator_iff_isClopen H positive).2 hPositiveClopen
  let toReal : Bool → ℝ := fun b => if b then 1 else 0
  have htoRealContinuous : Continuous toReal := by
    letI : DiscreteTopology Bool := inferInstance
    exact continuous_of_discreteTopology
  let realA : ℝ → ℝ := fun t => toReal (labelA t)
  let realC : ℝ → ℝ := fun t => toReal (labelC t)
  let realH : ℝ → ℝ := fun t => toReal (dominant t)
  have hrealACont : ContinuousOn realA A := htoRealContinuous.comp_continuousOn hcontA
  have hrealCCont : ContinuousOn realC C := htoRealContinuous.comp_continuousOn hcontC
  have hrealHCont : ContinuousOn realH H := htoRealContinuous.comp_continuousOn hdominantContinuous
  have hrealA01 : ∀ t ∈ A, realA t=0 ∨ realA t=1 := by
    intro t ht
    cases hbit : labelA t <;> simp [realA,toReal,hbit]
  have hrealC01 : ∀ t ∈ C, realC t=0 ∨ realC t=1 := by
    intro t ht
    cases hbit : labelC t <;> simp [realC,toReal,hbit]
  have hrealH01 : ∀ t ∈ H, realH t=0 ∨ realH t=1 := by
    intro t ht
    cases hbit : dominant t <;> simp [realH,toReal,hbit]
  have hrealAC : ∀ t, t∈A → t∈C → realA t=realC t := by
    intro t ha hc
    exact congrArg toReal (hAC t ha hc)
  have hrealAH : ∀ t, t∈A → t∈H → realA t=realH t := by
    intro t ha hh
    exact congrArg toReal (hApolar t ha hh)
  have hrealCH : ∀ t, t∈C → t∈H → realC t=realH t := by
    intro t hc hh
    exact congrArg toReal (hCpolar t hc hh)
  have hrealStart : realA 0=0 := by simp [realA,toReal,hAstart]
  have hrealFinish : realC 1=1 := by simp [realC,toReal,hCfinish]
  exact closed_cover_labels_cannot_switch
    A C H hAclosed hCclosed hHclosed hcover realA realC realH
    hrealACont hrealCCont hrealHCont hrealA01 hrealC01 hrealH01
    hrealAC hrealAH hrealCH hstart hfinish hrealStart hrealFinish

/-- A continuous two-valued label on a closed subset of `[0,1]` that differs
at the endpoints has a complementary open interval whose endpoint labels
differ. This is the compact-set step that produces the one-slab transition
alternative when the bridge-label argument has no bisector or bad overlap. -/
theorem compact_discrete_label_change_has_gap
    (F : Set ℝ) (label : ℝ → ℝ)
    (hFclosed : IsClosed F) (hlabel : ContinuousOn label F)
    (hbinary : ∀ t ∈ F, label t=0 ∨ label t=1)
    (hstart : (0:ℝ)∈F) (hfinish : (1:ℝ)∈F)
    (hstartLabel : label 0=0) (hfinishLabel : label 1=1) :
    ∃ a b, a∈F ∧ b∈F ∧ 0≤a ∧ a<b ∧ b≤1 ∧
      label a=0 ∧ label b=1 ∧ Set.Ioo a b ⊆ Fᶜ := by
  let zeroSet : Set ℝ := Set.Icc (0:ℝ) 1 ∩ (F ∩ label ⁻¹' {0})
  let oneSet : Set ℝ := Set.Icc (0:ℝ) 1 ∩ (F ∩ label ⁻¹' {1})
  have hzeroPre : IsClosed (F ∩ label ⁻¹' ({0}:Set ℝ)) :=
    hlabel.preimage_isClosed_of_isClosed hFclosed isClosed_singleton
  have honePre : IsClosed (F ∩ label ⁻¹' ({1}:Set ℝ)) :=
    hlabel.preimage_isClosed_of_isClosed hFclosed isClosed_singleton
  have hzeroClosed : IsClosed zeroSet := by
    dsimp [zeroSet]
    exact isClosed_Icc.inter hzeroPre
  have honeClosed : IsClosed oneSet := by
    dsimp [oneSet]
    exact isClosed_Icc.inter honePre
  have hzeroCompact : IsCompact zeroSet :=
    isCompact_Icc.of_isClosed_subset hzeroClosed Set.inter_subset_left
  have honeCompact : IsCompact oneSet :=
    isCompact_Icc.of_isClosed_subset honeClosed Set.inter_subset_left
  have hzeroMem : (0:ℝ)∈zeroSet := by
    change (0:ℝ)∈Set.Icc (0:ℝ) 1 ∧ (0:ℝ)∈F ∩ label ⁻¹' {0}
    exact ⟨by norm_num,⟨hstart,by simp [hstartLabel]⟩⟩
  have honeMem : (1:ℝ)∈oneSet := by
    change (1:ℝ)∈Set.Icc (0:ℝ) 1 ∧ (1:ℝ)∈F ∩ label ⁻¹' {1}
    exact ⟨by norm_num,⟨hfinish,by simp [hfinishLabel]⟩⟩
  obtain ⟨b,hb,hbMin⟩ := honeCompact.exists_isMinOn ⟨1,honeMem⟩ continuousOn_id
  have hbMin' : ∀ x∈oneSet, b≤x := by
    intro x hx
    exact (isMinOn_iff.mp hbMin) x hx
  have hbParts : b∈Set.Icc (0:ℝ) 1 ∧ b∈F ∧ label b=1 := by
    change b∈Set.Icc (0:ℝ) 1 ∧ b∈F ∩ label ⁻¹' {1}
    rcases hb with ⟨hbI,hbF,hbVal⟩
    exact ⟨hbI,hbF,by simpa using hbVal⟩
  let zeroBefore : Set ℝ := zeroSet ∩ Set.Icc (0:ℝ) b
  have hzeroBeforeClosed : IsClosed zeroBefore := by
    dsimp [zeroBefore]
    exact hzeroClosed.inter isClosed_Icc
  have hzeroBeforeCompact : IsCompact zeroBefore :=
    hzeroCompact.of_isClosed_subset hzeroBeforeClosed Set.inter_subset_left
  have hzeroBeforeMem : (0:ℝ)∈zeroBefore := by
    exact ⟨hzeroMem,⟨le_rfl,hbParts.1.1⟩⟩
  obtain ⟨a,ha,haMax⟩ := hzeroBeforeCompact.exists_isMaxOn
    ⟨0,hzeroBeforeMem⟩ continuousOn_id
  have haMax' : ∀ x∈zeroBefore, x≤a := by
    intro x hx
    exact (isMaxOn_iff.mp haMax) x hx
  have haParts :
      a∈Set.Icc (0:ℝ) 1 ∧ a∈F ∧ label a=0 ∧ a≤b := by
    change a∈zeroSet ∧ a∈Set.Icc (0:ℝ) b at ha
    rcases ha with ⟨haZero,haBefore⟩
    change a∈Set.Icc (0:ℝ) 1 ∧ a∈F ∩ label ⁻¹' {0} at haZero
    rcases haZero with ⟨haI,haF,haVal⟩
    exact ⟨haI,haF,by simpa using haVal,haBefore.2⟩
  have hab : a<b := by
    by_contra hnot
    have hba : b≤a := le_of_not_gt hnot
    have habEq : a=b := le_antisymm haParts.2.2.2 hba
    subst b
    rw [haParts.2.2.1] at hbParts
    norm_num at hbParts
  have hgap : Set.Ioo a b ⊆ Fᶜ := by
    intro x hx
    change x∉F
    intro hxF
    have hxLower : 0≤x := le_trans haParts.1.1 hx.1.le
    have hxUpper : x≤1 := le_trans hx.2.le hbParts.1.2
    have hxI : x∈Set.Icc (0:ℝ) 1 := ⟨hxLower,hxUpper⟩
    rcases hbinary x hxF with hxZero | hxOne
    · have hxZeroSet : x∈zeroSet := by
        change x∈Set.Icc (0:ℝ) 1 ∧ x∈F ∩ label ⁻¹' {0}
        exact ⟨hxI,hxF,by simp [hxZero]⟩
      have hxBefore : x∈zeroBefore :=
        ⟨hxZeroSet,⟨hxLower,hx.2.le⟩⟩
      have hxa := haMax' x hxBefore
      linarith [hx.1,hxa]
    · have hxOneSet : x∈oneSet := by
        change x∈Set.Icc (0:ℝ) 1 ∧ x∈F ∩ label ⁻¹' {1}
        exact ⟨hxI,hxF,by simp [hxOne]⟩
      have hbx := hbMin' x hxOneSet
      linarith [hx.2,hbx]
  exact ⟨a,b,haParts.2.1,hbParts.2.1,haParts.1.1,hab,hbParts.1.2,
    haParts.2.2.1,hbParts.2.2,hgap⟩

/-- If an open interval is covered by two closed, disjoint slab-time sets, it
lies entirely in one of them. -/
theorem open_interval_in_one_closed_slab
    (A C : Set ℝ) (a b : ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C)
    (hcover : Set.Ioo a b ⊆ A ∪ C)
    (hdisjoint : ∀ t∈Set.Ioo a b, ¬(t∈A ∧ t∈C)) :
    Set.Ioo a b ⊆ A ∨ Set.Ioo a b ⊆ C := by
  let A' : Set ℝ := A ∩ Set.Icc a b
  let C' : Set ℝ := C ∩ Set.Icc a b
  have hA'closed : IsClosed A' := by
    dsimp [A']
    exact hAclosed.inter isClosed_Icc
  have hC'closed : IsClosed C' := by
    dsimp [C']
    exact hCclosed.inter isClosed_Icc
  have hcover' : Set.Ioo a b ⊆ A' ∪ C' := by
    intro t ht
    rcases hcover ht with hA | hC
    · exact Or.inl ⟨hA,⟨ht.1.le,ht.2.le⟩⟩
    · exact Or.inr ⟨hC,⟨ht.1.le,ht.2.le⟩⟩
  have hdisjoint' : Set.Ioo a b ∩ (A' ∩ C')=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases ht with ⟨htI,⟨htA,htC⟩⟩
    exact hdisjoint t htI ⟨htA.1,htC.1⟩
  have hsplit :=
    (isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_Ioo : IsPreconnected (Set.Ioo a b)))
      A' C' hA'closed hC'closed hcover' hdisjoint'
  rcases hsplit with hA | hC
  · left
    intro t ht
    exact (hA ht).1
  · right
    intro t ht
    exact (hC ht).1

/-- Closedness carries a one-slab gap to both endpoint poses. -/
theorem closed_slab_contains_gap_endpoints
    (A : Set ℝ) (a b : ℝ) (hab : a<b)
    (hAclosed : IsClosed A) (hgap : Set.Ioo a b ⊆ A) :
    a∈A ∧ b∈A := by
  have hclosure : closure (Set.Ioo a b) ⊆ A := closure_minimal hgap hAclosed
  have ha : a∈closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl,hab.le⟩
  have hb : b∈closure (Set.Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le,le_rfl⟩
  exact ⟨hclosure ha,hclosure hb⟩

/-- If the closed label set contains the bridge and slab-overlap times, a
label-changing complementary gap is covered by exactly one full slab. This
formalizes the topological event that feeds the swept-tail estimate. -/
theorem compact_label_change_forces_single_slab_transition
    (A C H F : Set ℝ) (label labelA labelC : ℝ → ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C)
    (hFclosed : IsClosed F) (hlabel : ContinuousOn label F)
    (hbinary : ∀ t∈F, label t=0 ∨ label t=1)
    (hstart : (0:ℝ)∈F) (hfinish : (1:ℝ)∈F)
    (hstartLabel : label 0=0) (hfinishLabel : label 1=1)
    (hcover : Set.Icc (0:ℝ) 1 ⊆ (A ∪ C) ∪ H)
    (hHsubset : H⊆F) (hOverlapSubset : A∩C⊆F)
    (hlabelA : ∀ t, t∈F → t∈A → labelA t=label t)
    (hlabelC : ∀ t, t∈F → t∈C → labelC t=label t) :
    (∃ a b, a∈A ∧ b∈A ∧ Set.Ioo a b⊆A ∧ labelA a=0 ∧ labelA b=1) ∨
    (∃ a b, a∈C ∧ b∈C ∧ Set.Ioo a b⊆C ∧ labelC a=0 ∧ labelC b=1) := by
  obtain ⟨a,b,haF,hbF,ha0,hab,hb1,haLabel,hbLabel,hgapF⟩ :=
    compact_discrete_label_change_has_gap F label hFclosed hlabel hbinary
      hstart hfinish hstartLabel hfinishLabel
  have hnoH : ∀ t∈Set.Ioo a b, t∉H := by
    intro t ht htH
    exact hgapF ht (hHsubset htH)
  have hnoOverlap : ∀ t∈Set.Ioo a b, ¬(t∈A ∧ t∈C) := by
    intro t ht hboth
    exact hgapF ht (hOverlapSubset hboth)
  have hcoverGap : Set.Ioo a b⊆A∪C := by
    intro t ht
    have htIcc : t∈Set.Icc (0:ℝ) 1 :=
      ⟨le_trans ha0 ht.1.le,le_trans ht.2.le hb1⟩
    rcases hcover htIcc with hAC | htH
    · exact hAC
    · exact False.elim (hnoH t ht htH)
  rcases open_interval_in_one_closed_slab A C a b
      hAclosed hCclosed hcoverGap hnoOverlap with hA | hC
  · have hendpoints := closed_slab_contains_gap_endpoints A a b hab hAclosed hA
    left
    refine ⟨a,b,hendpoints.1,hendpoints.2,hA,?_,?_⟩
    · calc
        labelA a=label a := hlabelA a haF hendpoints.1
        _=0 := haLabel
    · calc
        labelA b=label b := hlabelA b hbF hendpoints.2
        _=1 := hbLabel
  · have hendpoints := closed_slab_contains_gap_endpoints C a b hab hCclosed hC
    right
    refine ⟨a,b,hendpoints.1,hendpoints.2,hC,?_,?_⟩
    · calc
        labelC a=label a := hlabelC a haF hendpoints.1
        _=0 := haLabel
    · calc
        labelC b=label b := hlabelC b hbF hendpoints.2
        _=1 := hbLabel

/-- The dominant-coordinate label of a continuous planar direction is
continuous on a set where it avoids the square bisectors. -/
theorem continuous_polar_dominant_label_of_no_bisector
    (H : Set ℝ) (v : ℝ → ℝ×ℝ)
    (hv : ContinuousOn v H)
    (hNoDiagonal : ∀ t∈H, (v t).1^2≠(v t).2^2) :
    ContinuousOn (polarDominantCoordinateLabel v) H := by
  classical
  let difference : ℝ → ℝ := fun t => (v t).1^2-(v t).2^2
  have hDifference : ContinuousOn difference H := by
    have hpoly : Continuous (fun q : ℝ×ℝ => q.1^2-q.2^2) := by
      exact (continuous_fst.pow 2).sub (continuous_snd.pow 2)
    exact hpoly.comp_continuousOn hv
  have hDifferenceNeZero : ∀ t∈H, difference t≠0 := by
    intro t ht hz
    have heq : (v t).1^2=(v t).2^2 := by
      dsimp [difference] at hz
      linarith
    exact hNoDiagonal t ht heq
  let positive : Set ℝ := {t | 0<difference t}
  let positiveOnH : Set H := (Subtype.val : H → ℝ) ⁻¹' positive
  have hDifferenceRestrict : Continuous (fun t : H => difference t.1) :=
    (continuousOn_iff_continuous_domRestrict).mp hDifference
  have hPositiveOpen : IsOpen positiveOnH := by
    change IsOpen ((fun t : H => difference t.1) ⁻¹' Set.Ioi 0)
    exact isOpen_Ioi.preimage hDifferenceRestrict
  have hNegativeOpen : IsOpen (positiveOnHᶜ) := by
    have hset : positiveOnHᶜ =
        (fun t : H => difference t.1) ⁻¹' Set.Iio 0 := by
      ext t
      simp only [positiveOnH, positive, Set.mem_compl_iff, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_Iio]
      have hnz := hDifferenceNeZero t.1 t.2
      constructor
      · intro hnot
        have hle : difference t.1≤0 := le_of_not_gt hnot
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exact False.elim (hnz heq)
      · intro hlt
        linarith
    rw [hset]
    exact isOpen_Iio.preimage hDifferenceRestrict
  have hPositiveClopen : IsClopen positiveOnH := by
    refine ⟨?_,hPositiveOpen⟩
    simpa only [compl_compl] using hNegativeOpen.isClosed_compl
  simpa [polarDominantCoordinateLabel,positive,difference] using
    (continuousOn_boolIndicator_iff_isClopen H positive).2 hPositiveClopen

/-- If the polar label is continuous on the bridge and agrees with the two
slab labels at every required overlap, differing marked endpoint labels force
the one-slab transition alternative. -/
theorem pasted_polar_labels_force_slab_transition
    (A C H : Set ℝ) (v : ℝ → ℝ×ℝ) (labelA labelC : ℝ → Bool)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C) (hHclosed : IsClosed H)
    (hcontA : ContinuousOn labelA ((A∩C)∪{0}))
    (hcontC : ContinuousOn labelC ((A∩C)∪{1}))
    (hv : ContinuousOn v H)
    (hNoDiagonal : ∀ t∈H, (v t).1^2≠(v t).2^2)
    (hAC : ∀ t, t∈A → t∈C → labelA t=labelC t)
    (hApolar : ∀ t, t∈A → t∈H →
      labelA t=polarDominantCoordinateLabel v t)
    (hCpolar : ∀ t, t∈C → t∈H →
      labelC t=polarDominantCoordinateLabel v t)
    (hstart : (0:ℝ)∈A) (hfinish : (1:ℝ)∈C)
    (hstartLabel : labelA 0=false) (hfinishLabel : labelC 1=true)
    (hcover : Set.Icc (0:ℝ) 1 ⊆ (A∪C)∪H) :
    (∃ a b, a∈A ∧ b∈A ∧ Set.Ioo a b⊆A ∧
      (if labelA a then (1:ℝ) else 0)=0 ∧ (if labelA b then (1:ℝ) else 0)=1) ∨
    (∃ a b, a∈C ∧ b∈C ∧ Set.Ioo a b⊆C ∧
      (if labelC a then (1:ℝ) else 0)=0 ∧ (if labelC b then (1:ℝ) else 0)=1) := by
  classical
  let overlap : Set ℝ := A∩C
  let A' : Set ℝ := overlap ∪ {0}
  let C' : Set ℝ := overlap ∪ {1}
  let F : Set ℝ := (A'∪C')∪H
  let toReal : Bool → ℝ := fun bit => if bit then 1 else 0
  let realA : ℝ → ℝ := fun t => toReal (labelA t)
  let realC : ℝ → ℝ := fun t => toReal (labelC t)
  let realH : ℝ → ℝ := fun t => toReal (polarDominantCoordinateLabel v t)
  have htoRealContinuous : Continuous toReal := by
    letI : DiscreteTopology Bool := inferInstance
    exact continuous_of_discreteTopology
  have hACclosed : IsClosed overlap := hAclosed.inter hCclosed
  have hA'closed : IsClosed A' := by
    dsimp [A']
    exact hACclosed.union isClosed_singleton
  have hC'closed : IsClosed C' := by
    dsimp [C']
    exact hACclosed.union isClosed_singleton
  have hrealACont : ContinuousOn realA A' :=
    htoRealContinuous.comp_continuousOn hcontA
  have hrealCCont : ContinuousOn realC C' :=
    htoRealContinuous.comp_continuousOn hcontC
  have hcontPolar := continuous_polar_dominant_label_of_no_bisector H v hv hNoDiagonal
  have hrealHCont : ContinuousOn realH H :=
    htoRealContinuous.comp_continuousOn hcontPolar
  have hrealAC : ∀ t, t∈A' → t∈C' → realA t=realC t := by
    intro t ha hc
    rcases ha with hac | ht0
    · exact congrArg toReal (hAC t hac.1 hac.2)
    · have htEq : t=0 := Set.mem_singleton_iff.mp ht0
      subst t
      rcases hc with hac | ht1
      · exact congrArg toReal (hAC 0 hstart hac.2)
      · have hfalse : (0:ℝ)=1 := Set.mem_singleton_iff.mp ht1
        norm_num at hfalse
  have hrealAH : ∀ t, t∈A' → t∈H → realA t=realH t := by
    intro t ha hh
    rcases ha with hac | ht0
    · exact congrArg toReal (hApolar t hac.1 hh)
    · have htEq : t=0 := Set.mem_singleton_iff.mp ht0
      subst t
      exact congrArg toReal (hApolar 0 hstart hh)
  have hrealCH : ∀ t, t∈C' → t∈H → realC t=realH t := by
    intro t hc hh
    rcases hc with hac | ht1
    · exact congrArg toReal (hCpolar t hac.2 hh)
    · have htEq : t=1 := Set.mem_singleton_iff.mp ht1
      subst t
      exact congrArg toReal (hCpolar 1 hfinish hh)
  obtain ⟨labelF,hlabelFcont,hlabelFA,hlabelFC,hlabelFH⟩ :=
    continuous_pasting_three_closed_labels A' C' H
      hA'closed hC'closed hHclosed realA realC realH
      hrealACont hrealCCont hrealHCont hrealAC hrealAH hrealCH
  have hFclosed : IsClosed F := by
    dsimp [F]
    exact (hA'closed.union hC'closed).union hHclosed
  have hstartMark : (0:ℝ)∈A' := by
    dsimp [A']
    exact Or.inr (by simp)
  have hfinishMark : (1:ℝ)∈C' := by
    dsimp [C']
    exact Or.inr (by simp)
  have hstartF : (0:ℝ)∈F := by
    dsimp [F]
    exact Or.inl (Or.inl hstartMark)
  have hfinishF : (1:ℝ)∈F := by
    dsimp [F]
    exact Or.inl (Or.inr hfinishMark)
  have hstartReal : labelF 0=0 := by
    rw [hlabelFA 0 hstartMark]
    simp [realA,toReal,hstartLabel]
  have hfinishReal : labelF 1=1 := by
    rw [hlabelFC 1 hfinishMark]
    simp [realC,toReal,hfinishLabel]
  have hlabelBinary : ∀ t∈F, labelF t=0 ∨ labelF t=1 := by
    intro t ht
    have hbool : ∀ bit : Bool, toReal bit=0 ∨ toReal bit=1 := by
      intro bit
      cases bit <;> simp [toReal]
    rcases ht with hAC' | hH
    · rcases hAC' with hA' | hC'
      · rw [hlabelFA t hA']
        exact hbool (labelA t)
      · rw [hlabelFC t hC']
        exact hbool (labelC t)
    · rw [hlabelFH t hH]
      exact hbool (polarDominantCoordinateLabel v t)
  have hHsubset : H⊆F := by
    intro t ht
    exact Or.inr ht
  have hOverlapSubset : A∩C⊆F := by
    intro t ht
    exact Or.inl (Or.inl (Or.inl ht))
  have hlabelAOnF : ∀ t, t∈F → t∈A → labelF t=realA t := by
    intro t htF htA
    rcases htF with hAC' | htH
    · rcases hAC' with htA' | htC'
      · exact hlabelFA t htA'
      · rcases htC' with htOverlap | ht1
        · exact hlabelFA t (Or.inl htOverlap)
        · have htEq : t=1 := Set.mem_singleton_iff.mp ht1
          subst t
          exact hlabelFA 1 (Or.inl ⟨htA,hfinish⟩)
    · have hEq := congrArg toReal (hApolar t htA htH)
      calc
        labelF t=realH t := hlabelFH t htH
        _=realA t := hEq.symm
  have hlabelCOnF : ∀ t, t∈F → t∈C → labelF t=realC t := by
    intro t htF htC
    rcases htF with hAC' | htH
    · rcases hAC' with htA' | htC'
      · rcases htA' with htOverlap | ht0
        · exact hlabelFC t (Or.inl htOverlap)
        · have htEq : t=0 := Set.mem_singleton_iff.mp ht0
          subst t
          exact hlabelFC 0 (Or.inl ⟨hstart,htC⟩)
      · exact hlabelFC t htC'
    · have hEq := congrArg toReal (hCpolar t htC htH)
      calc
        labelF t=realH t := hlabelFH t htH
        _=realC t := hEq.symm
  exact compact_label_change_forces_single_slab_transition
    A C H F labelF realA realC hAclosed hCclosed hFclosed hlabelFcont
    hlabelBinary hstartF hfinishF hstartReal hfinishReal hcover
    hHsubset hOverlapSubset
    (by intro t htA ht; exact (hlabelAOnF t htA ht).symm)
    (by intro t htC ht; exact (hlabelCOnF t htC ht).symm)

/-- The no-bisector event-3 theorem can take continuous slab-normal paths
directly: axis-label continuity follows from nonvanishing of the coordinate
difference, and the `x`-slab uses the perpendicular label convention. -/
theorem continuous_row_paths_force_slab_transition
    (A C H : Set ℝ) (polar xRow cRow : ℝ → ℝ×ℝ)
    (hAclosed : IsClosed A) (hCclosed : IsClosed C) (hHclosed : IsClosed H)
    (hcontX : ContinuousOn xRow ((A∩C)∪{0}))
    (hcontC : ContinuousOn cRow ((A∩C)∪{1}))
    (hcontPolar : ContinuousOn polar H)
    (hnoX : ∀ t∈(A∩C)∪{0}, (xRow t).1^2≠(xRow t).2^2)
    (hnoC : ∀ t∈(A∩C)∪{1}, (cRow t).1^2≠(cRow t).2^2)
    (hnoPolar : ∀ t∈H, (polar t).1^2≠(polar t).2^2)
    (hAC : ∀ t, t∈A → t∈C →
      polarDominantCoordinateLabel xRow t =
        Bool.not (polarDominantCoordinateLabel cRow t))
    (hApolar : ∀ t, t∈A → t∈H →
      polarDominantCoordinateLabel xRow t = polarDominantCoordinateLabel polar t)
    (hCpolar : ∀ t, t∈C → t∈H →
      Bool.not (polarDominantCoordinateLabel cRow t) = polarDominantCoordinateLabel polar t)
    (hstart : (0:ℝ)∈A) (hfinish : (1:ℝ)∈C)
    (hstartLabel : polarDominantCoordinateLabel xRow 0=false)
    (hfinishLabel : Bool.not (polarDominantCoordinateLabel cRow 1)=true)
    (hcover : Set.Icc (0:ℝ) 1 ⊆ (A∪C)∪H) :
    (∃ a b, a∈A ∧ b∈A ∧ Set.Ioo a b⊆A ∧
      (if polarDominantCoordinateLabel xRow a then (1:ℝ) else 0)=0 ∧
      (if polarDominantCoordinateLabel xRow b then (1:ℝ) else 0)=1) ∨
    (∃ a b, a∈C ∧ b∈C ∧ Set.Ioo a b⊆C ∧
      (if !(polarDominantCoordinateLabel cRow a) then (1:ℝ) else 0)=0 ∧
      (if !(polarDominantCoordinateLabel cRow b) then (1:ℝ) else 0)=1) := by
  let labelA : ℝ → Bool := polarDominantCoordinateLabel xRow
  let labelC : ℝ → Bool := fun t => Bool.not (polarDominantCoordinateLabel cRow t)
  have hcontA : ContinuousOn labelA ((A∩C)∪{0}) := by
    simpa [labelA] using
      continuous_polar_dominant_label_of_no_bisector ((A∩C)∪{0}) xRow hcontX hnoX
  have hcontCBase : ContinuousOn (polarDominantCoordinateLabel cRow) ((A∩C)∪{1}) :=
    continuous_polar_dominant_label_of_no_bisector ((A∩C)∪{1}) cRow hcontC hnoC
  have hnotContinuous : Continuous (fun bit : Bool => !bit) := by
    letI : DiscreteTopology Bool := inferInstance
    exact continuous_of_discreteTopology
  have hcontC : ContinuousOn labelC ((A∩C)∪{1}) :=
    hnotContinuous.comp_continuousOn hcontCBase
  have hAC' : ∀ t, t∈A → t∈C → labelA t=labelC t := by
    intro t ha hc
    exact hAC t ha hc
  have hApolar' : ∀ t, t∈A → t∈H →
      labelA t=polarDominantCoordinateLabel polar t := by
    intro t ha hh
    exact hApolar t ha hh
  have hCpolar' : ∀ t, t∈C → t∈H →
      labelC t=polarDominantCoordinateLabel polar t := by
    intro t hc hh
    exact hCpolar t hc hh
  have hstartLabel' : labelA 0=false := hstartLabel
  have hfinishLabel' : labelC 1=true := hfinishLabel
  simpa [labelA,labelC] using
    pasted_polar_labels_force_slab_transition A C H polar labelA labelC
      hAclosed hCclosed hHclosed hcontA hcontC hcontPolar hnoPolar
      hAC' hApolar' hCpolar' hstart hfinish hstartLabel' hfinishLabel' hcover

/-- Across any continuous full-slab interval whose projected normal changes
from the `4/5` x-sector to the `4/5` y-sector, every intermediate projective
ratio is attained. The proof uses one scalar polynomial on the whole interval,
so it also covers backtracking. -/
theorem continuous_square_direction_realizes_sector_ratio
    (x z : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hx : ContinuousOn x (Set.Icc a b))
    (hz : ContinuousOn z (Set.Icc a b))
    (hnonzero : ∀ t∈Set.Icc a b, 0<x t^2+z t^2)
    (hstart : z a^2≤(4/5:ℝ)^2*x a^2)
    (hfinish : x b^2≤(4/5:ℝ)^2*z b^2)
    (r : ℝ) (hrlow : 4/5≤r) (hrhigh : r≤5/4) :
    ∃ t∈Set.Icc a b, z t^2=r^2*x t^2 ∧ 0<x t^2+z t^2 := by
  let g : ℝ → ℝ := fun t => z t^2-r^2*x t^2
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop
  have hrLowSq : (4/5:ℝ)^2≤r^2 := by
    nlinarith [sq_nonneg (r-4/5)]
  have hrHighSq : r^2≤(5/4:ℝ)^2 := by
    nlinarith [sq_nonneg (5/4-r)]
  have hstartG : g a≤0 := by
    dsimp [g]
    have hprod := mul_nonneg (sub_nonneg.mpr hrLowSq) (sq_nonneg (x a))
    nlinarith [hstart,hprod]
  have hfinishScaled : (25/16:ℝ)*x b^2≤z b^2 := by
    have hmul := mul_le_mul_of_nonneg_left hfinish
      (by norm_num : (0:ℝ)≤25/16)
    nlinarith [hmul]
  have hfinishG : 0≤g b := by
    dsimp [g]
    have hprod := mul_le_mul_of_nonneg_right hrHighSq (sq_nonneg (x b))
    nlinarith [hfinishScaled,hprod]
  have htarget : (0:ℝ)∈Set.Icc (g a) (g b) := ⟨hstartG,hfinishG⟩
  have himage : (0:ℝ)∈g '' Set.Icc a b :=
    (intermediate_value_Icc hab.le hg) htarget
  rcases himage with ⟨t,ht,hgt⟩
  refine ⟨t,ht,?_,hnonzero t ht⟩
  dsimp [g] at hgt
  linarith [hgt]

/-- Endpoint sector ratios determine the entire projective ratio window swept
by a continuous direction. For start ratio `r₀` and terminal reciprocal ratio
`1/r₁`, every intermediate ratio is attained, regardless of backtracking. -/
theorem continuous_square_direction_realizes_ratio_window
    (x z : ℝ → ℝ) (a b r₀ r₁ r : ℝ) (hab : a<b)
    (hx : ContinuousOn x (Set.Icc a b))
    (hz : ContinuousOn z (Set.Icc a b))
    (hnonzero : ∀ t∈Set.Icc a b, 0<x t^2+z t^2)
    (hr₀ : 0≤r₀) (hr₁ : 0≤r₁) (hr : 0≤r)
    (hstart : z a^2≤r₀^2*x a^2)
    (hfinish : x b^2≤r₁^2*z b^2)
    (hrlow : r₀≤r) (hrhigh : r*r₁≤1) :
    ∃ t∈Set.Icc a b, z t^2=r^2*x t^2 ∧ 0<x t^2+z t^2 := by
  let g : ℝ → ℝ := fun t => z t^2-r^2*x t^2
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop
  have hrStartSq : r₀^2≤r^2 := by nlinarith [sq_nonneg (r-r₀)]
  have hstartG : g a≤0 := by
    dsimp [g]
    have hprod := mul_nonneg (sub_nonneg.mpr hrStartSq) (sq_nonneg (x a))
    nlinarith [hstart,hprod]
  have hrProduct0 : 0≤r*r₁ := mul_nonneg hr hr₁
  have hrProductSq : (r*r₁)^2≤1 := by
    nlinarith [sq_nonneg (1-r*r₁)]
  have hfinishScaled := mul_le_mul_of_nonneg_left hfinish (sq_nonneg r)
  have hfinishG : 0≤g b := by
    dsimp [g]
    have hprod := mul_nonneg (sub_nonneg.mpr hrProductSq) (sq_nonneg (z b))
    nlinarith [hfinishScaled,hprod]
  have htarget : (0:ℝ)∈Set.Icc (g a) (g b) := ⟨hstartG,hfinishG⟩
  have himage : (0:ℝ)∈g '' Set.Icc a b :=
    (intermediate_value_Icc hab.le hg) htarget
  rcases himage with ⟨t,ht,hgt⟩
  refine ⟨t,ht,?_,hnonzero t ht⟩
  dsimp [g] at hgt
  linarith [hgt]

/-- The same ratio window is swept when the interval runs from the y-major
endpoint toward the x-major endpoint. The scalar is reversed so its endpoint
signs again match the ordinary intermediate-value theorem. -/
theorem continuous_square_direction_realizes_ratio_window_reverse
    (x z : ℝ → ℝ) (a b r₀ r₁ r : ℝ) (hab : a<b)
    (hx : ContinuousOn x (Set.Icc a b))
    (hz : ContinuousOn z (Set.Icc a b))
    (hnonzero : ∀ t∈Set.Icc a b, 0<x t^2+z t^2)
    (hr₀ : 0≤r₀) (hr₁ : 0≤r₁) (hr : 0≤r)
    (hstart : x a^2≤r₁^2*z a^2)
    (hfinish : z b^2≤r₀^2*x b^2)
    (hrlow : r₀≤r) (hrhigh : r*r₁≤1) :
    ∃ t∈Set.Icc a b, z t^2=r^2*x t^2 ∧ 0<x t^2+z t^2 := by
  let g : ℝ → ℝ := fun t => r^2*x t^2-z t^2
  have hg : ContinuousOn g (Set.Icc a b) := by
    dsimp [g]
    fun_prop
  have hrStartSq : (r*r₁)^2≤1 := by
    have hproduct0 : 0≤r*r₁ := mul_nonneg hr hr₁
    have hdiff0 : 0≤1-r*r₁ := by linarith
    have hsum0 : 0≤1+r*r₁ := by linarith
    have hproduct := mul_nonneg hdiff0 hsum0
    nlinarith [hproduct]
  have hstartG : g a≤0 := by
    dsimp [g]
    have hmul := mul_le_mul_of_nonneg_left hstart (sq_nonneg r)
    have hprod := mul_nonneg (sub_nonneg.mpr hrStartSq) (sq_nonneg (z a))
    nlinarith [hmul,hprod]
  have hrLowSq : r₀^2≤r^2 := by nlinarith [sq_nonneg (r-r₀)]
  have hfinishG : 0≤g b := by
    dsimp [g]
    have hprod := mul_le_mul_of_nonneg_right hrLowSq (sq_nonneg (x b))
    nlinarith [hfinish,hprod]
  have htarget : (0:ℝ)∈Set.Icc (g a) (g b) := ⟨hstartG,hfinishG⟩
  have himage : (0:ℝ)∈g '' Set.Icc a b :=
    (intermediate_value_Icc hab.le hg) htarget
  rcases himage with ⟨t,ht,hgt⟩
  refine ⟨t,ht,?_,hnonzero t ht⟩
  dsimp [g] at hgt
  linarith [hgt]

/-- All eight rational directions used by the C++ sector-transition cover have
coordinate ratio in the continuously swept interval `[4/5,5/4]`. -/
theorem sector_transition_rational_ratios_in_band :
    (4/5:ℝ)≤204/253 ∧ 204/253≤5/4 ∧
    (4/5:ℝ)≤48/55 ∧ 48/55≤5/4 ∧
    (4/5:ℝ)≤65/72 ∧ 65/72≤5/4 ∧
    (4/5:ℝ)≤20/21 ∧ 20/21≤5/4 ∧
    (4/5:ℝ)≤253/204 ∧ 253/204≤5/4 ∧
    (4/5:ℝ)≤55/48 ∧ 55/48≤5/4 ∧
    (4/5:ℝ)≤72/65 ∧ 72/65≤5/4 ∧
    (4/5:ℝ)≤21/20 ∧ 21/20≤5/4 := by
  norm_num

/-- The high-ratio rational strips in the gated C++ cover lie beyond the
endpoint-ratio cutoffs supplied by the gated full-slab argument. -/
theorem gated_transition_rational_ratios_in_windows :
    (981/1000:ℝ)<696/697 ∧ 696/697<1 ∧
    (981/1000:ℝ)<7760/7809 ∧ 7760/7809<1 ∧
    (981/1000:ℝ)<10335/10528 ∧ 10335/10528<1 ∧
    (1211/1250:ℝ)<555/572 ∧ 555/572<1 := by
  norm_num

/-- Exact conversion from the tangent deviation of a bisector to the
corresponding smaller-to-larger coordinate ratio. -/
theorem gated_endpoint_tangent_ratio_cutoffs :
    (1-(981/1000:ℝ))/(1+981/1000)=19/1981 ∧
    (1-(1211/1250:ℝ))/(1+1211/1250)=39/2461 := by
  norm_num

/-- A lower bound on tangent deviation from a square bisector converts
directly into an upper bound on the endpoint's minor-to-major ratio. -/
theorem minor_major_ratio_le_of_bisector_tangent
    (x y m : ℝ) (hx : 0<x) (hy : 0≤y) (hm : 0≤m)
    (htangent : m≤(x-y)/(x+y)) :
    y/x≤(1-m)/(1+m) := by
  have hsum : 0<x+y := by linarith
  have hcross : m*(x+y)≤x-y := (le_div_iff₀ hsum).mp htangent
  have hratioCross : y*(1+m)≤x*(1-m) := by nlinarith [hcross]
  apply (div_le_div_iff₀ hx (by linarith : 0<1+m)).2
  nlinarith [hratioCross]

/-- Starting at a high-ratio endpoint and moving to a bisector, a tangent
margin at that endpoint guarantees every ratio from its cutoff through one. -/
theorem continuous_tangent_endpoint_to_bisector_sweeps_ratio_window
    (x z : ℝ → ℝ) (a b m r : ℝ) (hab : a<b)
    (hx : ContinuousOn x (Set.Icc a b)) (hz : ContinuousOn z (Set.Icc a b))
    (hnonzero : ∀ t∈Set.Icc a b, 0<x t^2+z t^2)
    (hx0 : 0<x a) (hz0 : 0≤z a)
    (hm0 : 0≤m) (hm1 : m<1)
    (htangent : m≤(x a-z a)/(x a+z a))
    (hbisector : x b^2=z b^2)
    (hrlow : (1-m)/(1+m)≤r) (hrhigh : r≤1) :
    ∃ t∈Set.Icc a b, z t^2=r^2*x t^2 ∧ 0<x t^2+z t^2 := by
  have hcutoffDen : 0<1+m := by linarith
  have hcutoff0 : 0≤(1-m)/(1+m) :=
    div_nonneg (by linarith) (le_of_lt hcutoffDen)
  have hratio := minor_major_ratio_le_of_bisector_tangent
    (x a) (z a) m hx0 hz0 hm0 htangent
  have hratioMul : z a≤((1-m)/(1+m))*x a :=
    (div_le_iff₀ hx0).1 hratio
  have hstartSq : z a^2≤((1-m)/(1+m))^2*x a^2 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hratioMul)
      (add_nonneg (mul_nonneg hcutoff0 hx0.le) hz0)
    nlinarith [hprod]
  have hfinishSq : x b^2≤(1:ℝ)^2*z b^2 := by nlinarith [hbisector]
  have hr0 : 0≤r := le_trans hcutoff0 hrlow
  exact continuous_square_direction_realizes_ratio_window
    x z a b ((1-m)/(1+m)) 1 r hab hx hz hnonzero
    hcutoff0 (by norm_num) hr0 hstartSq hfinishSq hrlow
    (by simpa using hrhigh)

/-- The same endpoint margin applies when the bisector comes first in time. -/
theorem continuous_bisector_to_tangent_endpoint_sweeps_ratio_window
    (x z : ℝ → ℝ) (a b m r : ℝ) (hab : a<b)
    (hx : ContinuousOn x (Set.Icc a b)) (hz : ContinuousOn z (Set.Icc a b))
    (hnonzero : ∀ t∈Set.Icc a b, 0<x t^2+z t^2)
    (hx1 : 0<x b) (hz1 : 0≤z b)
    (hm0 : 0≤m) (hm1 : m<1)
    (htangent : m≤(x b-z b)/(x b+z b))
    (hbisector : x a^2=z a^2)
    (hrlow : (1-m)/(1+m)≤r) (hrhigh : r≤1) :
    ∃ t∈Set.Icc a b, z t^2=r^2*x t^2 ∧ 0<x t^2+z t^2 := by
  have hcutoffDen : 0<1+m := by linarith
  have hcutoff0 : 0≤(1-m)/(1+m) :=
    div_nonneg (by linarith) (le_of_lt hcutoffDen)
  have hratio := minor_major_ratio_le_of_bisector_tangent
    (x b) (z b) m hx1 hz1 hm0 htangent
  have hratioMul : z b≤((1-m)/(1+m))*x b :=
    (div_le_iff₀ hx1).1 hratio
  have hfinishSq : z b^2≤((1-m)/(1+m))^2*x b^2 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hratioMul)
      (add_nonneg (mul_nonneg hcutoff0 hx1.le) hz1)
    nlinarith [hprod]
  have hstartSq : x a^2≤(1:ℝ)^2*z a^2 := by nlinarith [hbisector]
  have hr0 : 0≤r := le_trans hcutoff0 hrlow
  exact continuous_square_direction_realizes_ratio_window_reverse
    x z a b ((1-m)/(1+m)) 1 r hab hx hz hnonzero
    hcutoff0 (by norm_num) hr0 hstartSq hfinishSq hrlow
    (by simpa using hrhigh)

end OrourkeSofa
