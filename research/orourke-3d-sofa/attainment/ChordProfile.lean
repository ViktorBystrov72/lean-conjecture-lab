import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar comparisons in CHORD_PROFILE.md. For one crossing coordinate,
x is its signed increment from a to b and e is its signed increment
from the provisional center to the test point.
-/

namespace OrourkeSofa.ChordProfile

theorem coordinate {x e t : ℝ} (ht : 0 ≤ t) (ho : t ≤ 1-t)
    (left : -t*x ≤ 1+e) (right : (1-t)*x ≤ 1+e) :
    t*|x| ≤ 1+|e| ∧ (-1 ≤ x → (1-t)*|x| ≤ 1+|e|) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right ho hx)
        (le_trans right (by linarith [le_abs_self e]))
    · intro _
      linarith [le_abs_self e]
  · rw [abs_of_nonpos hx]
    constructor
    · linarith [le_abs_self e]
    · intro h
      have h1 := mul_le_mul_of_nonneg_left (show -x ≤ 1 by linarith)
        (show 0 ≤ 1-t by linarith)
      linarith [abs_nonneg e]

/-- The inequality remains sharp when the signed increment is negative. -/
theorem penalty {t x e k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) (h : k < t^2)
    (bound : t*|x| ≤ 1+|e|) : k*x^2 ≤ e^2 + k/(t^2-k) := by
  have a := mul_nonneg ht (abs_nonneg x)
  have b : t^2*x^2 ≤ (1+|e|)^2 := by
    have v := mul_self_le_mul_self a bound
    rw [← sq, mul_pow, sq_abs, ← sq] at v
    exact v
  have pos : 0 < t^2-k := by linarith
  have tpos : 0 < t^2 := by linarith
  apply le_of_mul_le_mul_left _ tpos
  rw [mul_add, ← mul_div_assoc, add_comm (t^2*e^2), ← sub_le_iff_le_add, le_div_iff₀ pos]
  have c := mul_le_mul_of_nonneg_left b (mul_nonneg hk pos.le)
  have d := sq_nonneg ((t^2-k)*|e|-k)
  rw [← sq_abs e]
  nlinarith only [c, d]

theorem profile {x y z e f d t k : ℝ}
    (ht : 0 ≤ t) (ho : t ≤ 1-t) (hk : 0 ≤ k) (h : k < t^2)
    (xl : -t*x ≤ 1+e) (xr : (1-t)*x ≤ 1+e)
    (yl : -t*y ≤ 1+f) (yr : (1-t)*y ≤ 1+f)
    (gate : -1 ≤ x ∨ -1 ≤ y) (slab : z^2 ≤ 1) (dist : e^2+f^2 ≤ d^2) :
    k*(x^2+y^2+z^2-1) ≤ d^2 + k/(t^2-k) + k/((1-t)^2-k) := by
  obtain ⟨a,b⟩ := coordinate ht ho xl xr
  obtain ⟨c,u⟩ := coordinate ht ho yl yr
  have hh : k < (1-t)^2 := by nlinarith
  have ht' : 0 ≤ 1-t := by linarith
  have sz := mul_le_mul_of_nonneg_left slab hk
  rcases gate with gx|gy
  · linarith only [dist, sz, penalty ht' hk hh (b gx), penalty ht hk h c]
  · linarith only [dist, sz, penalty ht' hk hh (u gy), penalty ht hk h a]

theorem onLine {x y z t : ℝ}
    (ht : 0 < t) (ho : t ≤ 1-t)
    (xl : -t*x ≤ 1+0) (xr : (1-t)*x ≤ 1+0)
    (yl : -t*y ≤ 1+0) (yr : (1-t)*y ≤ 1+0)
    (gate : -1 ≤ x ∨ -1 ≤ y) (slab : z^2 ≤ 1) :
    x^2+y^2+z^2 ≤ 1+1/t^2+1/(1-t)^2 := by
  have aux : ∀ r v : ℝ, 0 < r → r*|v| ≤ 1+|0| → v^2 ≤ 1/r^2 := by
    intro r v hr hv
    simp only [abs_zero, add_zero] at hv
    have a := mul_self_le_mul_self (mul_nonneg hr.le (abs_nonneg v)) hv
    rw [← sq, mul_pow, sq_abs, one_mul] at a
    exact (le_div_iff₀ (show 0 < r^2 by nlinarith)).mpr (by linarith)
  obtain ⟨a,b⟩ := coordinate ht.le ho xl xr
  obtain ⟨c,u⟩ := coordinate ht.le ho yl yr
  have ht' : 0 < 1-t := by linarith
  rcases gate with gx|gy
  · linarith only [slab, aux _ _ ht' (b gx), aux _ _ ht c]
  · linarith only [slab, aux _ _ ht' (u gy), aux _ _ ht a]

theorem sectionIdentity {t : ℝ} (ht : 0 < t) (ho : t ≤ 1-t) :
    (1/t^2+1/(1-t)^2)*(t*(1-t))^2 = 1-2*(t*(1-t)) := by
  have a : 0 < 1-t := by linarith
  rw [add_mul, mul_pow, ← mul_assoc, one_div_mul_cancel (by nlinarith : t^2 ≠ 0)]
  rw [mul_left_comm, one_div_mul_cancel (by nlinarith : (1-t)^2 ≠ 0)]
  ring

theorem gap {t L s : ℝ} (ht : 0 < t) (ho : t ≤ 1-t) (hl : 3 < L)
    (hs : s^2*(L+1) = L-3)
    (chord : L^2 ≤ 1+1/t^2+1/(1-t)^2) : 2*t ≤ 1-s := by
  have pos : 0 < t*(1-t) := mul_pos ht (by linarith)
  have a := mul_le_mul_of_nonneg_right chord (sq_nonneg (t*(1-t)))
  have b : ((L+1)*(t*(1-t))-1)*((L-1)*(t*(1-t))+1) ≤ 0 := by
    nlinarith only [a, sectionIdentity ht ho]
  have c : 0 < (L-1)*(t*(1-t))+1 := by
    linarith [mul_pos (show 0 < L-1 by linarith) pos]
  have d : (L+1)*(t*(1-t))-1 ≤ 0 := by
    by_contra! bad
    exact (mul_pos bad c).not_ge b
  have e : s^2 ≤ (1-2*t)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < L+1 by linarith)
    nlinarith only [hs, d]
  by_contra! bad
  nlinarith

theorem decreasing {s r : ℝ} (hs : 0 ≤ s) (h : s < r) (hr : r < 1) :
    (3+r^2)/(1+r) < (3+s^2)/(1+s) := by
  rw [div_lt_div_iff₀ (by linarith : 0 < 1+r) (by linarith : 0 < 1+s)]
  have a : 0 < 3-r-s-r*s := by
    nlinarith [mul_pos (show 0 < 1-s by linarith) (sub_pos.mpr hr)]
  nlinarith only [mul_pos (sub_pos.mpr h) a]

#print axioms coordinate
#print axioms penalty
#print axioms profile
#print axioms onLine
#print axioms sectionIdentity
#print axioms gap
#print axioms decreasing

end OrourkeSofa.ChordProfile
