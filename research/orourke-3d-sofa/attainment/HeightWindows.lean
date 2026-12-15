import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar checks for HEIGHT_WINDOWS.md and TWO_ALIGNMENTS.md
The sign selects an end of the body. The other comparisons use
horizontal and vertical lengths in the original units of the graph.
-/

namespace OrourkeSofa.HeightWindows

/-- An aligned end has the opposite sign of the favorable tilt. -/
theorem aligned (k j x z : ℝ) (j0 : j ≠ 0)
    (pos : 0 < z) (eq : k*x = j*z) : 0 < k*j*x := by
  rw [show k*j*x = j*(k*x) by ring, eq, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero j0) pos

/-- The competing end has strictly negative signed difference.
Here x is the abscissa minus u and z the distance to the top
transverse face. -/
theorem other (k j x z : ℝ) (k0 : k ≠ 0) (j0 : j ≠ 0)
    (pos : 0 ≤ z) (diff : z = 0 → x ≠ 0) (opp : k*j*x ≤ 0) :
    j*(k*x-j*z) < 0 := by
  rcases pos.eq_or_lt with e | p
  · have ne : k*j*x ≠ 0 := mul_ne_zero (mul_ne_zero k0 j0) (diff e.symm)
    rw [← e]
    linarith only [lt_of_le_of_ne opp ne]
  · linarith only [opp, mul_pos (sq_pos_of_ne_zero j0) p]

/-- Estimate at a material point from the realizing plane on its side.
V is the square root of the magnitude of its height derivative. -/
theorem witness (V s P C l L : ℝ) (p : 0 < P) (ps : 0 ≤ s)
    (sp : s ≤ P) (pv : P ≤ V) (c : 0 ≤ C)
    (bound : V^2*(l-L) ≤ s^2 + C*s*V) :
    P*(l-L) ≤ (1+C)*s := by
  have v : 0 < V := p.trans_le pv
  rcases le_total l L with h | h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr h))
      (mul_nonneg (by linarith) ps)
  have w : V*(l-L) ≤ (1+C)*s := by
    apply le_of_mul_le_mul_left _ v
    linarith only [bound, mul_le_mul_of_nonneg_left (sp.trans pv) ps]
  exact (mul_le_mul_of_nonneg_right pv (sub_nonneg.mpr h)).trans w

/-- Use the change in the function up to the endpoint of the short
interval to bound the active transverse slope. -/
theorem short_interval (T S b w q c K : ℝ) (b0 : 0 < b)
    (t : 0 < T) (s : 0 < S) (c0 : 0 < c) (k : 0 ≤ K)
    (width : w ≤ 4*b) (strip : q ≤ K*S*w)
    (test : c*b*T^2 ≤ S^2*b + T*q) :
    c*T ≤ (1+c+4*K)*S := by
  rcases le_total T S with a | a
  · linarith only [mul_le_mul_of_nonneg_left a c0.le, s, mul_nonneg k s.le]
  apply le_of_mul_le_mul_left _ (mul_pos b0 t)
  have h : q ≤ K*S*(4*b) := strip.trans
    (mul_le_mul_of_nonneg_left width (mul_nonneg k s.le))
  linarith only [test, mul_le_mul_of_nonneg_left h t.le,
    mul_le_mul_of_nonneg_left a (mul_nonneg b0.le s.le),
    mul_nonneg (mul_nonneg b0.le t.le) (mul_nonneg c0.le s.le)]

/-- Cancellation in the localized estimate (4), after squaring.
The positive scale r can be arbitrarily small compared with T. -/
theorem rectangle (r T m C : ℝ) (r0 : 0 < r) (t0 : 0 < T)
    (bound : (r^2/T)^2 ≤ C*(T*r*m)^3*r/T^2) :
    1 ≤ C*T^3*m^3 := by
  rw [div_pow, div_le_div_iff_of_pos_right (sq_pos_of_pos t0)] at bound
  apply le_of_mul_le_mul_right _ (pow_pos r0 4)
  linarith only [bound]

/-- The dyadic height estimate is linear in the small parameter,
even when the two unknown heights are very different. -/
theorem quadratic (L N P C : ℝ) (l : 0 < L) (n : 0 ≤ N)
    (p : 0 ≤ P) (c : 0 ≤ C) (bound : L^2 ≤ C*P*(L+P*N)*N) :
    L ≤ (1+2*C)*P*N := by
  rcases le_total L (P*N) with h | h
  · linarith only [h, mul_nonneg c (mul_nonneg p n)]
  apply le_of_mul_le_mul_left _ l
  linarith only [bound, mul_le_mul_of_nonneg_left h (mul_nonneg c (mul_nonneg p n)),
    mul_nonneg l.le (mul_nonneg p n)]

/-- Substituting the height estimate puts every last crossing
at the quadratic scale times the opposite modulus. -/
theorem crossing (r L N P C D : ℝ) (p : 0 ≤ P) (d : 0 ≤ D)
    (height : L ≤ C*P*N) (bound : r ≤ D*P*(L+P*N)) :
    r ≤ D*(C+1)*P^2*N := by
  linarith only [bound, mul_le_mul_of_nonneg_left height (mul_nonneg d p)]

/-- Apply the opposite witness estimate at the smaller slope K*P^2. -/
theorem smaller_slope (r L N P K A B D : ℝ) (p : 0 < P) (k : 0 < K)
    (b : 0 ≤ B) (n : 0 ≤ N) (large : 2*B*D ≤ K)
    (bound : r ≤ D*P^2*N) (opposite : N ≤ A*L + B*r/(K*P^2)) :
    N ≤ 2*A*L := by
  have h : B*r/(K*P^2) ≤ N/2 := by
    apply (div_le_iff₀ (mul_pos k (sq_pos_of_pos p))).mpr
    linarith only [mul_le_mul_of_nonneg_left bound b,
      mul_le_mul_of_nonneg_right large (mul_nonneg (sq_nonneg P) n)]
  linarith only [h, opposite]

#print axioms aligned
#print axioms other
#print axioms witness
#print axioms short_interval
#print axioms rectangle
#print axioms quadratic
#print axioms crossing
#print axioms smaller_slope

end OrourkeSofa.HeightWindows
