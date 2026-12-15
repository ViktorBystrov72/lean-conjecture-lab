import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Joining poses and projecting the horizontal row

Scalar identities and estimates in FLAT_BAND.md and FLAT_FLUX.md.
The force law, graph integration and existence of the joins are
separate written arguments.
-/

namespace OrourkeSofa.FlatBand
open SwitchTorque

/-- The affine path in the upper label interpolates the first tilt exactly. -/
theorem tilt (c t k J e u : ℝ) (hk : k ≠ 0) :
    (c-u*J*k*t*e) + k*(t+u*(J*t*e-(c+k*t)/k)) = (1-u)*(c+k*t) := by
  have h : k*((c+k*t)/k) = c+k*t := mul_div_cancel₀ _ hk
  linarith only [congrArg (fun x : ℝ => u*x) h]

/-- The second slope is not affine. This is the whole interpolation error. -/
theorem second_slope (c t k J e r u : ℝ) :
    (t+u*r)+(1-u)*e*(c-u*J*k*t*e) - ((1-u)*(t+e*c)+u*(t+r)) =
      -u*(1-u)*J*k*t*e^2 := by ring

/-- A full endpoint margin absorbs both errors uniformly near weight zero. -/
theorem retained (u old final margin err norm coeff : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ho : 0 ≤ old) (hm : 0 ≤ margin)
    (hf : 3*margin ≤ final) (hn : norm ≤ u*(1-u)*margin)
    (hc : coeff ≤ u*(1-u)*margin)
    (he : (1-u)*old+u*final-norm-coeff ≤ err) : u*margin ≤ err := by
  linarith only [he, mul_nonneg (sub_nonneg.mpr hu') ho,
    mul_le_mul_of_nonneg_left hf hu, hn, hc, mul_nonneg (sq_nonneg u) hm]

/-- After the two support probes the adverse horizontal term costs at most
one quarter of the available vertical term plus an error in the height scale. -/
theorem upper_rate (g x z h a b : ℝ) (hz : 0 ≤ z)
    (neg : 3*h^2 ≤ a) (cost : b ≤ h^2) (probe : x ≤ z/4+h^2/2)
    (bound : g ≤ -a+b+x-z/2) : g ≤ -h^2 := by
  linarith only [hz, neg, cost, probe, bound, sq_nonneg h]

/-- The inner abscissa has the opposite sign to the normalization error in
formula (3). Q and B are the sums of signed abscissas at outer and inner points. -/
theorem signed_projection (X Z L U : V) (s Q B v w j nu F z : ℝ)
    (bal : moment X Z L U = 0)
    (proj : Q-B = s*(Z.1/w+nu*Z.2.1+v/j*z)) :
    F*z-Q = s*(X.2.2/w-nu*(L.2.2-U.2.2)) + (F-s*(v/j))*z-B := by
  obtain ⟨h,t,_⟩ := components X Z L U bal
  rw [h, show Z.1 = -X.2.2 by linarith, neg_div] at proj
  linarith only [proj]

/-- In a lower packet the main term from the height pair has a full factor
of the slope, while the transverse error has two. -/
theorem lower_sign (load main T X L : ℝ) (ht : 0 ≤ T) (hl : 0 ≤ L)
    (small : T ≤ 1/2) (err : X ≤ T^2*L) (hm : 3*T*L ≤ main)
    (bound : main-X ≤ load) : X+T*L ≤ load := by
  linarith only [bound, hm, err,
    mul_le_mul_of_nonneg_right small (mul_nonneg ht hl), mul_nonneg ht hl]

/-- The projected signed estimate includes the error from inner abscissas. -/
theorem integrate (x y z r T m C : ℝ) (hr : 0 ≤ r)
    (pos : x ≤ y + r*z) (signed : y ≤ C*T*r*m) (area : z ≤ C*T*m) :
    x ≤ 2*C*T*r*m := by
  linarith only [pos, signed, mul_le_mul_of_nonneg_left area hr]

/-- Cancellation in the final area comparison uses no lower bound on T/B. -/
theorem final_area (T B W P m C D : ℝ) (ht : 0 < T) (hb : 0 < B)
    (hc : 0 ≤ C) (area : T*B ≤ C*T^2*W) (height : W ≤ D*P*m*B) :
    1 ≤ C*D*T*P*m := by
  apply le_of_mul_le_mul_right _ (mul_pos ht hb)
  linarith only [area, mul_le_mul_of_nonneg_left height (mul_nonneg hc (sq_nonneg T))]

#print axioms tilt
#print axioms second_slope
#print axioms retained
#print axioms upper_rate
#print axioms signed_projection
#print axioms lower_sign
#print axioms integrate
#print axioms final_area

end OrourkeSofa.FlatBand
