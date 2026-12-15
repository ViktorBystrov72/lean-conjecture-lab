import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Support, projection and area inequalities for LONG_SECTIONS.md.
The geometric input comes from the two crossing arguments.
-/

namespace OrourkeSofa.LongSections

theorem spanPolynomial {s L z : ℝ} (h : 3 ≤ L) (hz : 0 ≤ z)
    (e : z^2*(L+1) = L-3) (u : s < L*(1-z)) :
    2*(s-2)*L^2-s*(s-2)*L-s^2 < 0 := by
  have t : L*z < L-s := by linarith
  have a := mul_self_lt_mul_self (mul_nonneg (show 0 ≤ L by linarith) hz) t
  have b := mul_lt_mul_of_pos_right a (show 0 < L+1 by linarith)
  have c := congrArg (fun x : ℝ => x * L^2) e
  nlinarith only [b, c]

theorem inverseSpan {s L t : ℝ} (hs : 2 < s) (ht : 0 ≤ t)
    (e : t^2*(s-2) = s+6) (u : 2*(s-2)*L^2-s*(s-2)*L-s^2 < 0) :
    L < s*(1+t)/4 := by
  by_contra! bad
  have a : s*t ≤ 4*L-s := by linarith
  have b := mul_self_le_mul_self (mul_nonneg (show 0 ≤ s by linarith) ht) a
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ s-2 by linarith)
  have d := congrArg (fun x : ℝ => x * s^2) e
  nlinarith only [u, c, d]

theorem coversThree {s t : ℝ} (hs : 2 < s) (ht : 0 ≤ t)
    (e : t^2*(s-2) = s+6) (u : s < 3) : 3 < s*(1+t)/4 := by
  apply inverseSpan hs ht e
  nlinarith only [sq_pos_of_pos (sub_pos.mpr u)]

theorem strip {R m d e j a g : ℝ}
    (lo : -(j+a) ≤ R) (hi : R+m ≤ j+a)
    (span : e+2*d ≤ m) (upper : m ≤ e+g)
    (zero : 0 ≤ d) (inner : j-a ≤ d) :
    -(4*a-e)/2 ≤ j-a ∧ j-a ≤ g/2 := by
  constructor <;> linarith

theorem horizontal {p b l r m u c : ℝ} (hp : 0 ≤ p)
    (lo : -u ≤ r) (hi : r+m ≤ u) (left : -l/2 ≤ b+p*r)
    (right : b+p*(r+m) ≤ l/2) (size : c ≤ m) :
    |b| ≤ l/2+p*(u-c) := by
  rw [abs_le]
  have a := mul_le_mul_of_nonneg_left (show r+c ≤ u by linarith) hp
  have h := mul_le_mul_of_nonneg_left (show -u+c ≤ r+m by linarith) hp
  constructor <;> linarith

theorem trapezoidHeight (l p a j e : ℝ) :
    2*(l/2+p*(j+a-(e+2*max (j-a) 0))) =
    l+p*(4*a-2*e)-2*p*|j-a| := by
  rcases le_total 0 (j-a) with h|h
  · rw [abs_of_nonneg h, max_eq_left h]
    ring
  · rw [abs_of_nonpos h, max_eq_right h]
    ring

theorem trapezoidArea (H p k g : ℝ) :
    k/2*(H+(H-p*k))/2 + g/2*(H+(H-p*g))/2 =
      (2*H*(k+g)-p*(k^2+g^2))/4 := by ring

theorem envelope {k K p a h H : ℝ} (hk : 0 ≤ k) (s : k ≤ K)
    (ha : 0 ≤ a) (hp : a ≤ p) (lo : h ≤ H) (hi : a*K ≤ H) :
    2*h*k-p*k^2 ≤ 2*H*K-a*K^2 := by
  have u := mul_le_mul_of_nonneg_left s ha
  have v : 0 ≤ 2*H-a*(K+k) := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr s) v, mul_le_mul_of_nonneg_right lo hk,
    mul_le_mul_of_nonneg_right hp (sq_nonneg k)]

#print axioms spanPolynomial
#print axioms inverseSpan
#print axioms coversThree
#print axioms strip
#print axioms horizontal
#print axioms trapezoidHeight
#print axioms trapezoidArea
#print axioms envelope

end OrourkeSofa.LongSections
