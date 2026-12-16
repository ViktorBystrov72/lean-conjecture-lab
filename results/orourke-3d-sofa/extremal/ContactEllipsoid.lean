import ChordHole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OrourkeSofa

/-- Exact Pythagorean decomposition of a point into its chord-axis projection
and orthogonal residual. This is the projection calculation used by the
interval ellipsoid checker. -/
theorem chord_projection_components
    (vx vy vz dx dy dz : ℝ)
    (hD : 0 < dx^2+dy^2+dz^2) :
    let D2 := dx^2+dy^2+dz^2
    let dot := vx*dx+vy*dy+vz*dz
    let coeff := dot/D2
    (vx-coeff*dx)*dx+(vy-coeff*dy)*dy+(vz-coeff*dz)*dz=0 ∧
    (vx-coeff*dx)^2+(vy-coeff*dy)^2+(vz-coeff*dz)^2
      = vx^2+vy^2+vz^2-dot^2/D2 := by
  dsimp
  have hDne : dx^2+dy^2+dz^2 ≠ 0 := ne_of_gt hD
  constructor
  · field_simp [hDne]
    ring
  · field_simp [hDne]
    ring

/-- A point in the ellipsoid with each semiaxis enlarged by `rho` decomposes
into a point of the original ellipsoid plus a displacement of norm at most
`rho`. This is the scalar-coordinate form of the inclusion
`E(a,b)+rho*B ⊇ E(a+rho,b+rho)`. -/
theorem padded_ellipsoid_contains_inflated_point
    (s x y a b rho : ℝ) (ha : 0 < a) (hb : 0 < b) (hrho : 0 ≤ rho)
    (hinside : s^2/(a+rho)^2+(x^2+y^2)/(b+rho)^2 ≤ 1) :
    ∃ s0 x0 y0 : ℝ,
      s0^2/a^2+(x0^2+y0^2)/b^2 ≤ 1 ∧
      (s-s0)^2+(x-x0)^2+(y-y0)^2 ≤ rho^2 := by
  let A := a+rho
  let B := b+rho
  let s0 := a*s/A
  let x0 := b*x/B
  let y0 := b*y/B
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAne : A ≠ 0 := ne_of_gt hA
  have hBne : B ≠ 0 := ne_of_gt hB
  refine ⟨s0,x0,y0,?_,?_⟩
  · calc
      s0^2/a^2+(x0^2+y0^2)/b^2
          = s^2/A^2+(x^2+y^2)/B^2 := by
              dsimp [s0,x0,y0]
              field_simp [ne_of_gt ha,ne_of_gt hb,hAne,hBne]
      _ ≤ 1 := by simpa [A,B] using hinside
  · calc
      (s-s0)^2+(x-x0)^2+(y-y0)^2
          = rho^2*(s^2/A^2+(x^2+y^2)/B^2) := by
              dsimp [s0,x0,y0]
              field_simp [hAne,hBne]
              ; ring
      _ ≤ rho^2*1 := mul_le_mul_of_nonneg_left
          (by simpa [A,B] using hinside) (sq_nonneg rho)
      _ = rho^2 := by ring

end OrourkeSofa
