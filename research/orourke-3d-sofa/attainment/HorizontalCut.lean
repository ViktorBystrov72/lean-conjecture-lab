import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# The closed cut in the opposite gradient

These are the scalar steps in HORIZONTAL_CUT.md. The graph projection,
the area of contracted subsets of a face and the line integrals are
geometric inputs.
-/

namespace OrourkeSofa.HorizontalCut

/-- The cutoff includes equality even when the slope has positive area. -/
theorem cut (t h d D e v k : ℝ) (perp : v = t+e*d) (line : k = v-D*e)
    (err : |e*(d-D)| ≤ |t-h|/2) :
    (k < h ↔ t < h) ∧ (k = h ↔ t = h) ∧ (k ≤ h ↔ t ≤ h) := by
  have eq : k-h = t-h+e*(d-D) := by rw [line,perp]; ring
  rcases lt_trichotomy t h with lt | same | gt
  · rw [abs_of_neg (sub_neg.mpr lt)] at err
    have a : k < h := by linarith only [eq,lt,(abs_le.mp err).2]
    simp [a,lt,a.le,lt.le,a.ne,lt.ne]
  · rw [same,sub_self,abs_zero,zero_div] at err
    have a : k = h := by linarith only [same,eq,(abs_le.mp err).1,(abs_le.mp err).2]
    simp [same,a]
  · rw [abs_of_pos (sub_pos.mpr gt)] at err
    have a : h < k := by linarith only [eq,gt,(abs_le.mp err).1]
    simp [a.not_ge,gt.not_ge,a.not_gt,gt.not_gt,a.ne',gt.ne']

/-- Compare both supports before dividing by a slope difference. -/
theorem supports (t h d D q Q l L A B : ℝ)
    (at_q : h*q+D*l-B ≤ t*q+d*l-A) (at_Q : t*Q+d*L-A ≤ h*Q+D*L-B) :
    (h-t)*(q-Q) ≤ (D-d)*(L-l) := by
  linarith only [at_q,at_Q]

/-- Only the open part of the selected interval uses this division. -/
theorem interior (t h d D q Q l L K : ℝ) (lt : t < h)
    (mono : (h-t)*(q-Q) ≤ (D-d)*(L-l)) (lip : |D-d| ≤ K*(h-t)) :
    q ≤ Q+K*|L-l| := by
  have a := (le_abs_self ((D-d)*(L-l))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right lip (abs_nonneg (L-l))))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith only [mono,a]

/-- Centered test at twice the terminal slope. -/
theorem probe (h q D l A r : ℝ) (pos : 0 < h) (atZero : 0 ≤ A)
    (atDouble : 2*h*q-(h*q+D*l-A) ≤ 2*h^2) (err : D*l ≤ h*r) :
    q ≤ 2*h+r := by
  apply le_of_mul_le_mul_left _ pos
  linarith only [atDouble,atZero,err]

/-- The two-dimensional contraction bound retains half of the limiting
one-sixth margin when the two errors are at most h/12. -/
theorem facet (h Q b m : ℝ) (anchor : Q ≤ h/12) (last : b ≤ 2*h+h/12)
    (mean : m ≤ Q+2*(b-Q)/3) : m ≤ 3*h/2-h/12 := by
  linarith only [anchor,last,mean]

/-- The two weighted differences are in world coordinates. The projected
material abscissae include both the inner point and the frame correction. -/
theorem projection (Zx Xz Zy invW nu vo fp Qout Qin Z : ℝ)
    (moment : Zx = -Xz) (frame : Qout-Qin = invW*Zx+nu*Zy+vo*Z) :
    fp*Z-Qout = invW*Xz-nu*Zy+(fp-vo)*Z-Qin := by
  rw [moment] at frame
  linarith only [frame]

/-- Compare the signed displacement of the gate to the vertical moment.
The constants B and b can approach the same positive limit. -/
theorem charge (t X U D B b nu Zy : ℝ) (pt : 0 < t) (pb : 0 ≤ b)
    (pn : 0 ≤ nu) (height : b*U ≤ Zy) (gate : D*X ≤ B*t*U)
    (pB : 0 ≤ B) : b*nu*D*X ≤ B*t*(nu*Zy) := by
  linarith only [mul_le_mul_of_nonneg_left gate (mul_nonneg pb pn),
    mul_le_mul_of_nonneg_left height (mul_nonneg (mul_nonneg pB pt.le) pn)]

/-- A packet with zero first weight and a positive upper weight. -/
theorem empty (c T D U M r : ℝ) (pt : 0 < T) (pu : 0 < U)
    (balance : 0 ≤ (-c*T*D+M*T*r)*U) : c*D ≤ M*r := by
  apply le_of_mul_le_mul_right _ (mul_pos pt pu)
  linarith only [balance]

/-- Combine a uniform first-weight deficit with the two projected masses
and the lower bound from integrating on the opposite graph. -/
theorem deficit (P r c a K C m X Z E : ℝ) (pp : 0 < P) (pr : 0 < r)
    (pc : 0 ≤ c) (pk : 0 ≤ K) (first : a*r ≤ X) (second : Z ≤ P*m)
    (upper : E ≤ -c*P*X+K*r*Z) (lower : -C*P*r*m ≤ E)
    (small : (K+C)*m < c*a) : False := by
  linarith only [upper,lower,mul_le_mul_of_nonneg_left first (mul_nonneg pc pp.le),
    mul_le_mul_of_nonneg_left second (mul_nonneg pk pr.le),
    mul_lt_mul_of_pos_left small (mul_pos pp pr)]

#print axioms cut
#print axioms supports
#print axioms interior
#print axioms probe
#print axioms facet
#print axioms projection
#print axioms charge
#print axioms empty
#print axioms deficit

end OrourkeSofa.HorizontalCut
