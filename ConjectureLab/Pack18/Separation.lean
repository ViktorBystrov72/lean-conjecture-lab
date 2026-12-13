module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
An independent separating-axis proof for the real unit squares in the
18-square argument. Take coordinates in the frame of the first square.
The second frame can be written as (c,s), (s,-c), where c²+s²=1.
The reversal of the second axis preserves the square. The proof includes
parallel sides and allows tangency.
-/

@[expose] public section
namespace ConjectureLab.Pack18.Separation

/-- If the second centre is at (x,y), the interiors meet at (u,v) when
    its displacement from that point has second-frame coordinates (a,b)
    with both absolute values below 1/2. -/
def meet (c s x y : ℝ) : Prop :=
  ∃ u v a b : ℝ, |u| < 1/2 ∧ |v| < 1/2 ∧ |a| < 1/2 ∧ |b| < 1/2 ∧
      x = u + c*a + s*b ∧ y = v + s*a - c*b

private theorem first_axis {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (unit : c^2+s^2 = 1) (ay : |y| ≤ x) (au : |c*x+s*y| ≤ x)
    (av : |s*x-c*y| ≤ x) (gap : x < (1+c+s)/2) : meet c s x y := by
  have hx : 0 ≤ x := (abs_nonneg _).trans ay
  rcases hc.eq_or_lt with hc0 | pc
  · subst c
    have eq : s = 1 := by nlinarith only [hs,unit]
    subst s
    have xh : |x/2| < 1/2 := by rw [abs_div, abs_of_nonneg hx]; norm_num; linarith
    have yh : |y/2| < 1/2 := by rw [abs_div]; norm_num; linarith
    exact ⟨x/2,y/2,y/2,x/2,xh,yh,yh,xh,by ring,by ring⟩
  rcases hs.eq_or_lt with hs0 | ps
  · subst s
    have eq : c = 1 := by nlinarith only [hc,unit]
    subst c
    have xh : |x/2| < 1/2 := by rw [abs_div, abs_of_nonneg hx]; norm_num; linarith
    have yh : |y/2| < 1/2 := by rw [abs_div]; norm_num; linarith
    exact ⟨x/2,y/2,x/2,-(y/2),xh,yh,xh,by rwa [abs_neg],by ring,by ring⟩
  let t := x/(1+c+s)
  have den : 0 < 1+c+s := by positivity
  have eq : x = t*(1+c+s) := (div_mul_cancel₀ x den.ne').symm
  have t0 : 0 ≤ t := div_nonneg hx den.le
  have th : t < 1/2 := (div_lt_iff₀ den).mpr (by linarith only [gap])
  have at' : |t| < 1/2 := by rwa [abs_of_nonneg t0]
  have eq' := congrArg (fun u : ℝ => u*t) unit
  have up : y-t*(s-c) ≤ t := by
    apply le_of_mul_le_mul_left _ ps
    have e := congrArg (fun w : ℝ => c*w) eq
    linarith only [eq, e, eq', (abs_le.mp au).2]
  have down : -t ≤ y-t*(s-c) := by
    apply le_of_mul_le_mul_left _ pc
    have e := congrArg (fun w : ℝ => s*w) eq
    linarith only [eq, e, eq', (abs_le.mp av).2]
  exact ⟨t,y-t*(s-c),t,t,at',(abs_le.mpr ⟨down,up⟩).trans_lt th,at',at',
    by linarith only [eq],by ring⟩

private theorem signed_first {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (unit : c^2+s^2 = 1) (ay : |y| ≤ |x|) (au : |c*x+s*y| ≤ |x|)
    (av : |s*x-c*y| ≤ |x|) (gap : |x| < (1+c+s)/2) : meet c s x y := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at ay au av gap
    exact first_axis hc hs unit ay au av gap
  · rw [abs_of_nonpos h] at ay au av gap
    have yu : |c*(-x)+s*(-y)| ≤ -x := by
      rw [show c*(-x)+s*(-y) = -(c*x+s*y) by ring, abs_neg]
      exact au
    have yv : |s*(-x)-c*(-y)| ≤ -x := by
      rw [show s*(-x)-c*(-y) = -(s*x-c*y) by ring, abs_neg]
      exact av
    obtain ⟨u,v,a,b,hu,hv,ha,hb,ex,ey⟩ :=
      first_axis hc hs unit (show |-y| ≤ -x by rwa [abs_neg]) yu yv gap
    exact ⟨-u,-v,-a,-b,by rwa [abs_neg],by rwa [abs_neg],by rwa [abs_neg],by rwa [abs_neg],
      by linarith only [ex],by linarith only [ey]⟩

private theorem stronger_first {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (unit : c^2+s^2 = 1)
    (order : max |c*x+s*y| |s*x-c*y| ≤ max |x| |y|)
    (gap : max |x| |y| < (1+c+s)/2) : meet c s x y := by
  rcases le_total |y| |x| with hy | hx
  · rw [max_eq_left hy] at order gap
    exact signed_first hc hs unit hy (max_le_iff.mp order).1 (max_le_iff.mp order).2 gap
  · rw [max_eq_right hx] at order gap
    have e1 : |c*y+s*(-x)| ≤ |y| := by
      rw [show c*y+s*(-x) = -(s*x-c*y) by ring,abs_neg]
      exact (max_le_iff.mp order).2
    have e2 : |s*y-c*(-x)| ≤ |y| := by
      rw [show s*y-c*(-x) = c*x+s*y by ring]
      exact (max_le_iff.mp order).1
    obtain ⟨u,v,a,b,hu,hv,ha,hb,ex,ey⟩ :=
      signed_first hc hs unit (show |-x| ≤ |y| by rwa [abs_neg]) e1 e2 gap
    exact ⟨-v,u,b,-a,by rwa [abs_neg],hu,hb,by rwa [abs_neg],
      by linarith only [ey],by linarith only [ex]⟩

private theorem first_quadrant {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (unit : c^2+s^2 = 1) (gap : max |x| |y| < (1+c+s)/2)
    (other : max |c*x+s*y| |s*x-c*y| < (1+c+s)/2) : meet c s x y := by
  rcases le_total (max |c*x+s*y| |s*x-c*y|) (max |x| |y|) with h | h
  · exact stronger_first hc hs unit h gap
  · have fx : c*(c*x+s*y)+s*(s*x-c*y) = x := by linear_combination x*unit
    have fy : s*(c*x+s*y)-c*(s*x-c*y) = y := by linear_combination y*unit
    obtain ⟨u,v,a,b,hu,hv,ha,hb,ex,ey⟩ :=
      stronger_first hc hs unit (by rw [fx,fy]; exact h) other
    refine ⟨a,b,u,v,ha,hb,hu,hv,?_,?_⟩
    · linear_combination -fx + c*ex + s*ey + a*unit
    · linear_combination -fy + s*ex - c*ey + b*unit

private theorem positive_first {c s x y : ℝ} (hc : 0 ≤ c)
    (unit : c^2+s^2 = 1) (gap : max |x| |y| < (1+c+|s|)/2)
    (other : max |c*x+s*y| |s*x-c*y| < (1+c+|s|)/2) : meet c s x y := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at gap other
    exact first_quadrant hc h unit gap other
  · rw [abs_of_nonpos h] at gap other
    have flip : max |c*x+(-s)*(-y)| |(-s)*x-c*(-y)| < (1+c+(-s))/2 := by
      rw [neg_mul_neg,show (-s)*x-c*(-y) = -(s*x-c*y) by ring,abs_neg]
      exact other
    obtain ⟨u,v,a,b,hu,hv,ha,hb,ex,ey⟩ :=
      first_quadrant hc (neg_nonneg.mpr h) (by rwa [neg_sq]) (by rwa [abs_neg]) flip
    exact ⟨u,-v,a,-b,hu,by rwa [abs_neg],ha,by rwa [abs_neg],
      by linarith only [ex],by linarith only [ey]⟩

/-- Disjoint open squares admit a separating side normal of either tile.
    Coordinates are in the first frame and there are no restrictions on
    the signs or arithmetic type of the relative rotation. -/
theorem separating_axis {c s x y : ℝ} (unit : c^2+s^2 = 1) (h : ¬ meet c s x y) :
    (1+|c|+|s|)/2 ≤ |x| ∨ (1+|c|+|s|)/2 ≤ |y| ∨
    (1+|c|+|s|)/2 ≤ |c*x+s*y| ∨ (1+|c|+|s|)/2 ≤ |s*x-c*y| := by
  by_contra! gaps
  apply h
  obtain ⟨hx,hy,hu,hv⟩ := gaps
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc] at hx hy hu hv
    exact positive_first hc unit (max_lt hx hy) (max_lt hu hv)
  · rw [abs_of_nonpos hc] at hx hy hu hv
    have flip : max |(-c)*x+(-s)*y| |(-s)*x-(-c)*y| < (1+(-c)+|(-s)|)/2 := by
      rw [show (-c)*x+(-s)*y = -(c*x+s*y) by ring,
        show (-s)*x-(-c)*y = -(s*x-c*y) by ring,abs_neg,abs_neg,abs_neg]
      exact max_lt hu hv
    obtain ⟨u,v,a,b,he,hf,ha,hb,ex,ey⟩ :=
      positive_first (neg_nonneg.mpr hc) (by rwa [neg_sq,neg_sq])
        (by rw [abs_neg]; exact max_lt hx hy) flip
    exact ⟨u,v,-a,-b,he,hf,by rwa [abs_neg],by rwa [abs_neg],
      by linarith only [ex],by linarith only [ey]⟩

end ConjectureLab.Pack18.Separation
