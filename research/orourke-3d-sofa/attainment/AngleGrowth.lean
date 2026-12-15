import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar checks for ANGULAR_WORK.md and RUNNING_MINIMUM.md

Taylor expansion in a fixed chart, estimates from two heights,
the small step obstruction, growth and the sign of the mixed chord.
-/

namespace OrourkeSofa.AngleGrowth

theorem transverse (u v r s e : ℝ)
    (dot : r*s+u+v=0) (a : |r| ≤ e) (b : |s| ≤ e) :
    |u+v| ≤ e^2 := by
  rw [show u+v= -(r*s) by linarith, abs_neg, abs_mul, sq]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem pairings (a x L g : ℝ) (pos : 0 < L) :
    (x-a)*g-(x-a)^2/(2*L) ≤ L*g^2/2 := by
  field_simp
  linarith only [sq_nonneg (x-a-L*g)]

theorem graph (x g l M r : ℝ) (hl : 0 < l) (lo : l*|x| ≤ |g|)
    (hi : |g| ≤ M*r) : |x| ≤ M*r/l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact lo.trans hi

theorem secant (a b w h K z : ℝ) (hh : 0 < h)
    (ha : |a| ≤ z) (hb : |b| ≤ z)
    (diff : |w-(b-a)/h| ≤ K) : |w| ≤ K + 2*z/h := by
  have h₁ : |b-a| ≤ 2*z := by
    have hh₁ := abs_le.mp ha
    have hh₂ := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [hh₁.1,hh₁.2,hh₂.1,hh₂.2]
  calc
    |w| = |w-(b-a)/h+(b-a)/h| := by rw [sub_add_cancel]
    _ ≤ |w-(b-a)/h|+|(b-a)/h| := abs_add_le _ _
    _ ≤ K + 2*z/h := by
      rw [abs_div, abs_of_pos hh]
      exact add_le_add diff (div_le_div_of_nonneg_right h₁ hh.le)

theorem derivative (d z m : ℝ) (hd : 0 < d)
    (hz : d^8 ≤ z) (hm : |m| ≤ d^39) :
    |m/z^2| ≤ d^23 := by
  have h : 0 < z := lt_of_lt_of_le (by positivity) hz
  rw [abs_div, abs_of_pos (sq_pos_of_pos h)]
  apply (div_le_iff₀ (by positivity : 0 < z^2)).2
  calc
    |m| ≤ d^39 := hm
    _ = d^23*((d^8)*(d^8)) := by ring
    _ ≤ d^23*z^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) hz)
        (by positivity)

theorem errorGap (d K : ℝ) (hd : 0 < d) (a b c : ℕ) (small : K*d^a < 1) :
    K*d^(a+(b+c)) < d^b*d^c := by
  rw [pow_add d a, ← mul_assoc, ← pow_add d b]
  simpa only [one_mul] using
    (mul_lt_mul_of_pos_right small (pow_pos hd (b+c)))

theorem height (s w a b c d : ℝ) (h : 0 < w) (hs : 0 < s)
    (hb : b ≤ c) (hg : a ≤ b) (support : s*w*c ≤ d) :
    s*w*a ≤ d :=
  (mul_le_mul_of_nonneg_left (hg.trans hb) (mul_pos hs h).le).trans support

theorem running (h n a b I : ℝ) (hh : 0 < h)
    (growth : I ≤ n*(2*h)^2) (area : h*(a-b) ≤ I) :
    a-b ≤ 4*n*h := by
  apply le_of_mul_le_mul_left _ hh
  linarith only [growth, area]

theorem gapCost (h r z : ℝ) (lo : 0 ≤ h) (hi : h ≤ r)
    (hz : 0 ≤ z) : z*h^2 ≤ z*r*h := by
  have hh := mul_le_mul_of_nonneg_right hi lo
  linarith only [mul_le_mul_of_nonneg_left hh hz]

theorem wrongSign (d L K A v w err t r : ℝ)
    (lt : v < w) (lo : 0 < d) (hi : d ≤ L)
    (a : K ≤ d*A/2)
    (difference : t ≤ -A*(w-v)+err)
    (angle : r ≤ d*t+K*(w-v)) :
    r ≤ -(d*A/2)*(w-v)+L*|err| := by
  have k := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr lt.le)
  have z := mul_le_mul_of_nonneg_left (le_abs_self err) lo.le
  have x := mul_le_mul_of_nonneg_right hi (abs_nonneg err)
  linarith only [k,z,x,angle,mul_le_mul_of_nonneg_left difference lo.le]

#print axioms transverse
#print axioms pairings
#print axioms graph
#print axioms secant
#print axioms derivative
#print axioms errorGap
#print axioms height
#print axioms running
#print axioms gapCost
#print axioms wrongSign

end OrourkeSofa.AngleGrowth
