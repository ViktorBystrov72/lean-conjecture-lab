import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Algebra of the narrow rectangle cut

The coordinates, centroid inequalities, boundary exclusion, segment
interpolation and area comparison in ANISOTROPIC_LIMIT.md.
-/

namespace OrourkeSofa.NarrowCut

theorem coordinates (x d X Y z a t C p y u c : ℝ)
    (hp : d*p=X-x) (hy : d^2*y=Y)
    (hu : d^2*u=z+x*X-x^2/2) (hc : d^2*c=C-x^2/2-d*x*a) :
    d^2*(c-u-a*p-t*y)=C-z-(x+d*a)*X-t*Y := by
  linear_combination hc - hu - d*a*hp - t*hy

theorem centroid (a b g m v w : ℝ)
    (pos : a^2/2+(a+g)*v+m*w ≤ b)
    (neg : a^2/2+(a-g)*v+m*w ≤ b)
    (contact : b=(a+v)^2/2) :
    g*|v|+m*w ≤ v^2/2 := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
    linarith only [pos, contact]
  · rw [abs_of_nonpos h]
    linarith only [neg, contact]

theorem top (m g h v : ℝ) (mh : 0 < m) (hh : 0 < h) (hg : 0 < g)
    (small : |v| ≤ g) : v^2/2 < g*|v|+m*h := by
  have hv := mul_le_mul_of_nonneg_right small (abs_nonneg v)
  rw [← pow_two, sq_abs] at hv
  linarith only [hv, mul_nonneg hg.le (abs_nonneg v), mul_pos mh hh]

theorem side (m g h L w : ℝ) (mh : 0 < m) (hh : 0 < h)
    (angle : 2*m < g*L) (small : L*h ≤ g) (lp : 0 < L) (lo : -h ≤ w) :
    (L*h)^2/2 < g*(L*h)+m*w := by
  have hv := mul_le_mul_of_nonneg_right small (mul_pos lp hh).le
  linarith only [hv, mul_lt_mul_of_pos_right angle hh,
    mul_le_mul_of_nonneg_left lo mh.le]

theorem segment (d h L z f b : ℝ)
    (chord : f-b ≤ z*(1-z)*(2*L*h*d)^2/2) :
    f-b ≤ L^2*h^2*d^2/2 := by
  linarith only [chord, sq_nonneg ((2*z-1)*L*h*d)]

theorem gain (A k K h : ℝ) (hh : 0 < h)
    (small : 3*K*h < A*k) : K*h^2 < A*k*h/3 := by
  linarith only [mul_lt_mul_of_pos_right small hh]

theorem fiber (mass d R B K : ℝ)
    (width : mass^2 ≤ (2*d*(R+B))*(K*d^5)) :
    mass^2 ≤ d^6*(2*K*(R+B)) := by
  linarith only [width]

theorem noStrip (L R K : ℝ) (one : 1 ≤ R)
    (bound : (2*R*L)^2 ≤ K^2*(R+1)) : 2*R*L^2 ≤ K^2 := by
  have h := mul_le_mul_of_nonneg_left (show R+1 ≤ 2*R by linarith) (sq_nonneg K)
  apply le_of_mul_le_mul_left _ (show 0 < 2*R by linarith)
  linarith only [bound, h]

#print axioms coordinates
#print axioms centroid
#print axioms top
#print axioms side
#print axioms segment
#print axioms gain
#print axioms fiber
#print axioms noStrip

end OrourkeSofa.NarrowCut
