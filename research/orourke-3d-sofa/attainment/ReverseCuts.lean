import FrameRates
import Mathlib.Tactic.Linarith

/-!
# Two cuts with a horizontal second contact line

The rates are multiplied by the positive product of the row norms.
The finite estimates used at the selected cut do not divide by the
width margin, which can vanish.
-/

namespace OrourkeSofa.ReverseCuts

open FrameRates

/-- At fixed first row, the height velocity is parallel to the third row. -/
theorem fixed_first (c t e x y z : ℝ) :
    let v := t+e*c
    scaledRate c t e v 0 0 1 c x y z =
      -widthSq c t * (-v*x+e*y+z) / widthSq e v := by
  have h := transverse c t e 0 0 1 x y z
  dsimp only at h ⊢
  rw [show 0+1*c+e*0 = c by ring] at h
  rw [h]
  simp only [zero_mul, sub_zero, neg_zero, zero_div, zero_add]
  unfold widthSq
  ring

/-- Signed slope velocity at fixed d = c + kt and fixed e. -/
theorem signed_slope (c t e k σ x y z : ℝ) :
    let v := t+e*c
    scaledRate c t e v (-σ*k) σ 0 (σ*(1-e*k)) x y z =
      σ*(k*(1+v*t)+v*c+e)*(x+c*y+t*z) / widthSq c t +
      σ*(1-e*k)*(e*t-c)*(-v*x+e*y+z) / widthSq e v := by
  have h := transverse c t e (-σ*k) σ 0 x y z
  dsimp only at h ⊢
  rw [show σ+0*c+e*(-σ*k) = σ*(1-e*k) by ring] at h
  rw [h]
  ring

/-- The d velocity at fixed signed slope. -/
theorem tilt (c t e x y z : ℝ) :
    let v := t+e*c
    scaledRate c t e v 1 0 0 e x y z =
      -(1+v*t)*(x+c*y+t*z) / widthSq c t +
      e*(e*t-c)*(-v*x+e*y+z) / widthSq e v := by
  have h := transverse c t e 1 0 0 x y z
  dsimp only at h ⊢
  rw [show 0+0*c+e*1 = e by ring] at h
  rw [h]
  ring

/-- The envelope comparison in the reflected coordinate x = −u. -/
theorem selected (K L G ρ U J g : ℝ)
    (h : (g+L*U-J) ≤ G*(K*g+ρ)) :
    L*U+(1-G*K)*g-G*ρ ≤ J := by linarith

/-- A positive height excess forces a small interpolation length.
C includes the constants of the transverse comparison and the probe. -/
theorem small_change (C h W ℓ : ℝ) (hl : 0 ≤ ℓ)
    (hs : C*h^2 ≤ 1/2) (bound : ℓ ≤ C*h*(W+h*ℓ)) :
    ℓ ≤ 2*C*h*W := by
  linarith only [bound, mul_le_mul_of_nonneg_right hs hl]

/-- The extra slope displacement stays small relative to the chord. -/
theorem correction (J h ℓ C W D : ℝ) (hj : 0 ≤ J) (hh : 0 ≤ h)
    (hb : ℓ ≤ C*h*W) (hd : D ≤ J*h*ℓ) : D ≤ J*C*h^2*W := by
  linarith only [hd, mul_le_mul_of_nonneg_left hb (mul_nonneg hj hh)]

/-- Both endpoint slacks are small at a point lost to a chord. -/
theorem both_slacks (a b θ E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < θ) (hr : θ < 1) (he : 0 ≤ E)
    (lost : (1-θ)*a+θ*b ≤ θ*(1-θ)*E) : a ≤ E ∧ b ≤ E := by
  have hp := sub_pos.mpr hr
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [lost, mul_nonneg hl.le hb, mul_nonneg (sq_nonneg (1-θ)) he]
  · apply le_of_mul_le_mul_left _ hl
    linarith only [lost, mul_nonneg hp.le ha, mul_nonneg (sq_nonneg θ) he]

/-- Use the support estimate also at the lower cut before comparing
its cubic loss with the budget at scale T. -/
theorem lower_cost (r T ω : ℝ) (hr : 0 ≤ r) (ht : r ≤ T) (hw : r ≤ ω) :
    (r*r*ω)^3 ≤ (T*r*ω)^3 := by
  have ho := hr.trans hw
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hr) ho) _

#print axioms fixed_first
#print axioms signed_slope
#print axioms tilt
#print axioms selected
#print axioms small_change
#print axioms correction
#print axioms both_slacks
#print axioms lower_cost

end OrourkeSofa.ReverseCuts
