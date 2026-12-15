import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Moment about the common direction

Finite steps in FLAT_PARALLEL.md. The inner height displacement can have
large negative part. Only its upper bound enters the comparison.
-/

namespace OrourkeSofa.FlatParallel
open SwitchTorque

/-- Material component of a moment along (0,1,k). -/
def axial (k : ℝ) (w n : V) : ℝ := (cross w n).2.1 + k*(cross w n).2.2

/-- The constant term cancels precisely at k*D = 1. -/
theorem second (k D eps l B f X x v e : ℝ) (h : k*D = 1) :
    axial k (x, -D-eps*(l-B), f+X-1) (v,-e,-1) =
      (1-k*e)*x + v*(f+X+k*eps*(l-B)) := by
  unfold axial cross
  dsimp
  linarith only [congrArg (fun z => v*z) h]

theorem first (k x y z c t : ℝ) :
    axial k (x,y,z) (1,c,t) = z-k*y+(k*c-t)*x := by
  unfold axial cross
  dsimp
  ring

theorem lower (k x y z ny nz s : ℝ) :
    axial k (x,y,z) (-(k*ny-nz)*s,-ny,-nz) =
      -(k*ny-nz)*(x+s*(z-k*y)) := by
  unfold axial cross
  dsimp
  ring

/-- B need not be nonnegative. The coefficient of B is nonnegative. -/
theorem inner (g q d B K u R : ℝ) (hg : 0 ≤ g) (hq : q ≤ -d*B)
    (hd : 0 ≤ K*u-g*d) (hb : B ≤ R) :
    g*q+K*u*B ≤ (K*u-g*d)*R := by
  linarith only [mul_le_mul_of_nonneg_left hq hg, mul_le_mul_of_nonneg_left hb hd]

/-- The comparison with the corner improves the lower moment on one sign. -/
theorem corner (x q h a : ℝ) (hx : 0 ≤ x) (hh : 0 ≤ h)
    (ha : 0 < a) (ha' : a ≤ 1) (test : x+h+a*q ≤ 0) :
    q ≤ 0 ∧ x+q ≤ 0 := by
  have hq : q ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [test, hx, hh]) ha
  exact ⟨hq, by linarith only [test, hh, mul_le_mul_of_nonpos_right ha' hq]⟩

/-- S denotes the positive square root of the band scale T. -/
theorem scale (S T r rho : ℝ) (ht : 0 < T) (hs : S^2 = T) (hr : r^2 ≤ rho) :
    2*r*S ≤ T^2+rho/T := by
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  linarith only [sq_nonneg (r-T*S), congrArg (fun z => T^2*z) hs, hr]

theorem outer (g Q K l H d : ℝ) (contact : Q = H-d*l) :
    g*Q+K*l = g*H+(K-g*d)*l := by
  rw [contact]
  ring

/-- All variables except the constants can be averaged quantities here. -/
theorem absorb (m K D L A n R : ℝ) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (small : 4*K*D ≤ m) (signed : m*A-2*K*n ≤ R)
    (opposite : n ≤ 2*L+D*A) : m*A ≤ 2*R+8*K*L := by
  linarith only [signed, mul_le_mul_of_nonneg_left opposite hk,
    mul_le_mul_of_nonneg_right small ha]

theorem height (e s L A : ℝ) (hl : 0 ≤ L) (small : 2*s ≤ e)
    (probe : e*L-A ≤ s*L) : e*L ≤ 2*A := by
  linarith only [probe, mul_le_mul_of_nonneg_right small hl]

/-- Transfer the bound on the rectangle to both projected weights. -/
theorem weights (T E X Z inside C : ℝ) (hc : 0 ≤ C)
    (half : Z ≤ 2*inside) (area : inside ≤ C*T*E^2)
    (packet : X ≤ C*T^2*Z) :
    Z ≤ 2*C*T*E^2 ∧ X ≤ 2*C^2*T^3*E^2 := by
  have hz : Z ≤ 2*C*T*E^2 := by linarith only [area, half]
  exact ⟨hz, by linarith only [packet,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hc (sq_nonneg T))]⟩

#print axioms second
#print axioms first
#print axioms lower
#print axioms inner
#print axioms corner
#print axioms scale
#print axioms outer
#print axioms absorb
#print axioms height
#print axioms weights

end OrourkeSofa.FlatParallel
