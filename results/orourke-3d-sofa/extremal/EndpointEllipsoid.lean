import ContactHeight
import ContactEllipsoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrourkeSofa

/-- In chord-aligned coordinates, the exact endpoint sample's corner lies in
the padded forbidden ellipsoid for the `ps` chord. The `parallel` coordinate
is the signed projection of the corner-to-midpoint vector; `perpendicular` is
the norm of its orthogonal component. -/
theorem endpoint_sample_ps_corner_in_padded_ellipsoid :
    ∃ s0 x0 y0 : ℝ,
      s0^2/(7*Real.sqrt endpointPSChordLengthSquared/40)^2
          +(x0^2+y0^2)/(Real.sqrt endpointPSChordLengthSquared/8)^2 ≤ 1 ∧
      ((-Real.sqrt endpointPSParallelSquared)-s0)^2
          +(Real.sqrt endpointPSPerpendicularSquared-x0)^2+y0^2
            ≤ (Real.sqrt endpointPSChordLengthSquared/4-1)^2 := by
  let D : ℝ := Real.sqrt endpointPSChordLengthSquared
  let a : ℝ := 7*D/40
  let b : ℝ := D/8
  let rho : ℝ := D/4-1
  let parallel : ℝ := -Real.sqrt endpointPSParallelSquared
  let perpendicular : ℝ := Real.sqrt endpointPSPerpendicularSquared
  have hDlo : (4 : ℝ) < D := by
    dsimp [D,endpointPSChordLengthSquared]
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hrho : 0 ≤ rho := by dsimp [rho]; linarith [hDlo]
  have hparallelNonneg : 0 ≤ endpointPSParallelSquared := by
    norm_num [endpointPSParallelSquared]
  have hperpendicularNonneg : 0 ≤ endpointPSPerpendicularSquared := by
    norm_num [endpointPSPerpendicularSquared]
  have hparallelSq : parallel^2=endpointPSParallelSquared := by
    dsimp [parallel]
    rw [neg_sq, Real.sq_sqrt hparallelNonneg]
  have hperpendicularSq : perpendicular^2=endpointPSPerpendicularSquared := by
    dsimp [perpendicular]
    exact Real.sq_sqrt hperpendicularNonneg
  have hmajor : a+rho=17*D/40-1 := by dsimp [a,rho]; ring
  have hminor : b+rho=3*D/8-1 := by dsimp [b,rho]; ring
  have hinside : parallel^2/(a+rho)^2+(perpendicular^2+0^2)/(b+rho)^2 ≤ 1 := by
    rw [hparallelSq,hperpendicularSq,hmajor,hminor]
    simpa [D] using bridge_contact_endpoint_sample_ps_inner_ellipsoid_margin.le
  obtain ⟨s0,x0,y0,hEllipsoid,hPadding⟩ :=
    padded_ellipsoid_contains_inflated_point parallel perpendicular 0 a b rho
      ha hb hrho hinside
  refine ⟨s0,x0,y0,?_,?_⟩
  · simpa [a,b,D] using hEllipsoid
  · simpa [parallel,perpendicular,rho,D] using hPadding

end OrourkeSofa
