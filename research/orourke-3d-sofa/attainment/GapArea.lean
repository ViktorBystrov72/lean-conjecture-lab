import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two scales at an isolated outer contact

Scalar steps in GAP_AREA.md, NO_ISOLATED_PAIR.md and PAIRED_WINDOWS.md.
These lemmas do not assert geometric or variational hypotheses.
-/

namespace OrourkeSofa.GapArea

/-- Normalize a signed slope as u > 0 and change q by the same sign.
The second available slope is w. -/
theorem gate_box (u w T r A K q X : ℝ)
    (hT : 0 < T) (hr : 0 < r) (hK : 0 < K)
    (u0 : T ≤ K * u) (gap : T ≤ K * (w-u))
    (X0 : 0 ≤ X) (A0 : 0 ≤ A)
    (fail : -A*T*r ≤ -X - u*q)
    (bound : -X - w*q ≤ A*T*r)
    (size : u ≤ K*T) :
    |q| ≤ 2*K*A*r ∧ X ≤ (1+2*K^2)*A*T*r := by
  have up : 0 < u := pos_of_mul_pos_right (hT.trans_le u0) hK.le
  have low : T*(-q) ≤ 2*K*A*T*r := by
    by_cases h : 0 ≤ q
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hT.le (neg_nonpos.mpr h))
        (by positivity)
    · have aux : (w-u)*(-q) ≤ 2*A*T*r := by linarith
      calc
        T*(-q) ≤ K*(w-u)*(-q) :=
          mul_le_mul_of_nonneg_right gap (by linarith)
        _ = K*((w-u)*(-q)) := mul_assoc _ _ _
        _ ≤ K*(2*A*T*r) := mul_le_mul_of_nonneg_left aux hK.le
        _ = _ := by ring
  have high : T*q ≤ 2*K*A*T*r := by
    by_cases h : 0 ≤ q
    · have aux : u*q ≤ A*T*r := by linarith
      calc
        T*q ≤ K*u*q := mul_le_mul_of_nonneg_right u0 h
        _ = K*(u*q) := mul_assoc _ _ _
        _ ≤ K*(A*T*r) := mul_le_mul_of_nonneg_left aux hK.le
        _ ≤ _ := by nlinarith [show 0 ≤ K*A*T*r by positivity]
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith))
        (by positivity)
  have absq : |q| ≤ 2*K*A*r := by
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left _ hT
      linarith
    · apply le_of_mul_le_mul_left _ hT
      linarith
  refine ⟨absq, ?_⟩
  have aux := mul_le_mul_of_nonneg_left (abs_le.mp absq).1 up.le
  have aux' := mul_le_mul_of_nonneg_right size (show 0 ≤ 2*K*A*r by positivity)
  linarith

/-- A witness at the last crossing cannot be close to the central
height relative to its transverse displacement. -/
theorem tilt_at_witness (T C q d l h A : ℝ)
    (hT : 0 < T) (hq : 0 < q)
    (small : 2*(A+h) ≤ T*q)
    (plane : T*q+d*l ≤ A+h) (tilt : |d| ≤ C*T^2) :
    d*l < 0 ∧ q ≤ 2*C*T*|l| := by
  have neg : d*l < 0 := by linarith [mul_pos hT hq]
  have a := mul_le_mul_of_nonneg_right tilt (abs_nonneg l)
  rw [← abs_mul, abs_of_neg neg] at a
  refine ⟨neg, le_of_mul_le_mul_left ?_ hT⟩
  linarith

/-- Two affine evaluations force a slope in a fixed multiple of the
original band.  The sign of the vertical displacement is encoded
by l' = k*l, k > 1. -/
theorem patch (T q l k s d A f c η : ℝ)
    (hT : 0 < T) (hq : 0 < q) (hk : 1 < k)
    (A0 : 0 ≤ A) (η0 : 0 < η)
    (deep : T*q ≤ 2*f)
    (hit : s*q+d*l-A = f)
    (other : s*q+d*(k*l)-A < f)
    (slope : c*s^2 ≤ |d|) (height : η*q ≤ T*|l|) :
    d*l < 0 ∧ T ≤ 2*s ∧ A ≤ s*q ∧ c*η*s < T := by
  have neg : d*l < 0 := by
    by_contra! h
    have a := mul_nonneg (sub_nonneg.mpr hk.le) h
    linarith
  have fp : 0 < f := by linarith [mul_pos hT hq]
  have lo : T ≤ 2*s := by
    apply le_of_mul_le_mul_right _ hq
    linarith
  have sp : 0 < s := by linarith
  have cost := mul_le_mul slope height (by positivity) (abs_nonneg d)
  have eq : |d| * (T*|l|) = T*(-(d*l)) := by
    rw [← abs_of_neg neg, abs_mul]
    ring
  rw [eq] at cost
  have sq : 0 < s*q := mul_pos sp hq
  refine ⟨neg,lo,by linarith,lt_of_mul_lt_mul_right ?_ sq.le⟩
  have a := mul_lt_mul_of_pos_left (show -(d*l) < s*q by linarith) hT
  linarith

/-- It is essential that the lower scale be positive but unnecessary
to bound its ratio to the upper scale from below. -/
theorem incompatible_areas (T r area c C : ℝ)
    (T0 : 0 < T) (r0 : 0 < r) (late : C*T^2 < c)
    (patch_area : c*r^2 ≤ T*area)
    (gap_area : area ≤ C*T*r^2) : False := by
  have a := mul_le_mul_of_nonneg_left gap_area T0.le
  have b := mul_lt_mul_of_pos_right late (sq_pos_of_pos r0)
  linarith

/-- Two evaluations of a supporting affine function in the
coordinates of one maximizer. D is the signed height term. -/
theorem sample (s q D A h f ξ θ : ℝ) (a : 0 ≤ A)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (fp : 0 < f)
    (witness : s*q+D-A ≤ h) (active : f = s*(ξ*q)+θ*D-A) :
    f ≤ θ*h+(ξ-θ)*s*q ∧ (1-ξ)*s*q+(1-θ)*D ≤ h := by
  constructor
  · linarith only [active, mul_le_mul_of_nonneg_left witness θ0,
      mul_nonneg (sub_nonneg.mpr θ1) a]
  · linarith only [witness, active, fp]

/-- On the lower rectangle every sufficiently large positive slope
has negative height term of comparable magnitude. -/
theorem first_patch (s q D A f ξ θ : ℝ) (s0 : 0 < s) (q0 : 0 < q)
    (a : 0 ≤ A) (θ0 : 0 < θ) (θ1 : θ < 1) (ξ1 : ξ ≤ 1/2)
    (fp : 0 < f) (active : f = s*(ξ*q)+θ*D-A)
    (test : (1-ξ)*s*q+(1-θ)*D ≤ s*q/4) :
    s*q/4 ≤ -D ∧ θ*(-D) < ξ*s*q := by
  have h : s*q/4 ≤ (1-θ)*(-D) := by
    linarith only [test, mul_le_mul_of_nonneg_right ξ1 (mul_pos s0 q0).le]
  have pos : 0 < -D := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) h) (sub_nonneg.mpr θ1.le)
  exact ⟨by linarith only [h, mul_pos θ0 pos], by linarith only [active, fp, a]⟩

/-- On the higher rectangle a negative slope, of magnitude s, has
positive height term. The upper bound uses the same witness. -/
theorem second_patch (s q D A f ξ θ : ℝ) (s0 : 0 < s) (q0 : 0 < q)
    (a : 0 ≤ A) (θ0 : 0 < θ) (θ1 : θ ≤ 1/2)
    (ξ0 : θ/4 ≤ ξ) (fp : 0 < f) (active : f = -s*(ξ*q)+θ*D-A)
    (test : (1-ξ)*(-s)*q+(1-θ)*D ≤ s*q) :
    s*q/4 < D ∧ D ≤ 4*s*q := by
  have sq := mul_pos s0 q0
  have lo : s*q/4 < D := by
    apply lt_of_mul_lt_mul_left _ θ0.le
    linarith only [active, fp, a, mul_le_mul_of_nonneg_right ξ0 sq.le]
  have dp : 0 < D := lt_trans (by positivity) lo
  have xp : 0 ≤ ξ := by linarith only [ξ0, θ0]
  refine ⟨lo, ?_⟩
  linarith only [test, mul_le_mul_of_nonneg_right θ1 dp.le, mul_nonneg xp sq.le]

#print axioms gate_box
#print axioms tilt_at_witness
#print axioms patch
#print axioms incompatible_areas
#print axioms sample
#print axioms first_patch
#print axioms second_patch

end OrourkeSofa.GapArea
