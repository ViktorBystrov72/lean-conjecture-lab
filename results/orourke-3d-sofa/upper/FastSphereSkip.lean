import WingAperture
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 1000000

namespace OrourkeSofa

/-- If the outward upper bound on a sphere radius is no larger than a lower
bound on the distance of an offset rectangle from the tube axis, its sphere
section is empty. The C++ fast skip obtains `perpendicularLower` from
`k^2*(x^2+z^2)` and drops the additional nonnegative squared transverse term. -/
theorem fast_sphere_section_skip_sound
    (radiusSqUpper perpendicularSqLower kSqLower offsetSqLower
      nearestX nearestZ : ℤ)
    (radius x z k p u : ℝ)
    (hNearestXNonneg : 0≤nearestX) (hNearestZNonneg : 0≤nearestZ)
    (hNearestX : (nearestX:ℝ)/1000000≤|x|)
    (hNearestZ : (nearestZ:ℝ)/1000000≤|z|)
    (hKSqNonneg : 0≤kSqLower) (hKSqLower : (kSqLower:ℝ)/1000000≤k^2)
    (hOffsetSqLower : (offsetSqLower:ℝ)/1000000≤
      (nearestX:ℝ)^2/1000000^2+(nearestZ:ℝ)^2/1000000^2)
    (hPerpendicularLower : (perpendicularSqLower:ℝ)/1000000≤
      ((kSqLower:ℝ)/1000000)*((offsetSqLower:ℝ)/1000000))
    (hRadiusUpper : (radius:ℝ)^2/1000000^2≤(radiusSqUpper:ℝ)/1000000)
    (hSkip : radiusSqUpper≤perpendicularSqLower) :
    (radius:ℝ)^2/1000000^2≤
      k^2*(x^2+z^2)+(p*x-u*z)^2 := by
  have hNearestXNonnegReal : (0:ℝ)≤(nearestX:ℝ)/1000000 := by positivity
  have hNearestZNonnegReal : (0:ℝ)≤(nearestZ:ℝ)/1000000 := by positivity
  have hxSq : (nearestX:ℝ)^2/1000000^2≤x^2 := by
    have h := mul_nonneg
      (sub_nonneg.mpr hNearestX)
      (add_nonneg (abs_nonneg x) hNearestXNonnegReal)
    nlinarith [h,sq_abs x]
  have hzSq : (nearestZ:ℝ)^2/1000000^2≤z^2 := by
    have h := mul_nonneg
      (sub_nonneg.mpr hNearestZ)
      (add_nonneg (abs_nonneg z) hNearestZNonnegReal)
    nlinarith [h,sq_abs z]
  have hOffsetToWorld :
      (offsetSqLower:ℝ)/1000000≤x^2+z^2 := by
    nlinarith [hOffsetSqLower,hxSq,hzSq]
  have hKLowerReal : 0≤(kSqLower:ℝ)/1000000 := by positivity
  have hProductLower :
      ((kSqLower:ℝ)/1000000)*((offsetSqLower:ℝ)/1000000)≤
        k^2*(x^2+z^2) := by
    calc
      _ ≤ ((kSqLower:ℝ)/1000000)*(x^2+z^2) :=
        mul_le_mul_of_nonneg_left hOffsetToWorld hKLowerReal
      _ ≤ k^2*(x^2+z^2) :=
        mul_le_mul_of_nonneg_right hKSqLower (by positivity)
  have hPerp :
      (perpendicularSqLower:ℝ)/1000000≤k^2*(x^2+z^2) :=
    hPerpendicularLower.trans hProductLower
  have hSkipCast : (radiusSqUpper:ℝ)≤(perpendicularSqLower:ℝ) := by
    exact_mod_cast hSkip
  have hSkipReal :
      (radiusSqUpper:ℝ)/1000000≤(perpendicularSqLower:ℝ)/1000000 :=
    div_le_div_of_nonneg_right hSkipCast (by norm_num)
  have hRadius :
      (radius:ℝ)^2/1000000^2≤k^2*(x^2+z^2) :=
    hRadiusUpper.trans (hSkipReal.trans hPerp)
  exact hRadius.trans (le_add_of_nonneg_right (sq_nonneg (p*x-u*z)))

/-- Source-level composition for the fast C++ branch: `min_abs` supplies the
offset lower bounds, `square(...).lo` supplies the vertical factor, and the
directed `down`/`up` operations supply the two rounded squared-distance
endpoints. Therefore the integer branch condition is a valid no-intersection
certificate. -/
theorem cxx_fast_sphere_skip_branch_sound
    (frame : PolarCxxLowPolarPlacementFrame)
    (xOffset zOffset : PolarCxxInterval) (sphereRadius : ℤ)
    (x z k p u : ℝ)
    (hXOrdered : xOffset.lo≤xOffset.hi)
    (hZOrdered : zOffset.lo≤zOffset.hi)
    (hX : polarCxxContains xOffset x) (hZ : polarCxxContains zOffset z)
    (hVerticalOrdered : frame.vertical.lo≤frame.vertical.hi)
    (hK : polarCxxContains frame.vertical k)
    (hBranch : polarCxxUp (sphereRadius^2) 1000000 ≤
      polarCxxDown
        ((polarCxxIntervalSquare frame.vertical).lo *
          polarCxxDown
            ((polarBoundsMinAbs xOffset.lo xOffset.hi)^2+
              (polarBoundsMinAbs zOffset.lo zOffset.hi)^2) 1000000)
        1000000) :
    (sphereRadius:ℝ)^2/1000000^2 ≤
      k^2*(x^2+z^2)+(p*x-u*z)^2 := by
  let nearestX := polarBoundsMinAbs xOffset.lo xOffset.hi
  let nearestZ := polarBoundsMinAbs zOffset.lo zOffset.hi
  let offsetSqLower := polarCxxDown (nearestX^2+nearestZ^2) 1000000
  let verticalSqLower := (polarCxxIntervalSquare frame.vertical).lo
  let perpendicularSqLower := polarCxxDown
    (verticalSqLower*offsetSqLower) 1000000
  let radiusSqUpper := polarCxxUp (sphereRadius^2) 1000000
  have hNearestX : (nearestX:ℝ)/1000000≤|x| := by
    dsimp [nearestX]
    exact polar_bounds_min_abs_le_abs hXOrdered hX.1 hX.2
  have hNearestZ : (nearestZ:ℝ)/1000000≤|z| := by
    dsimp [nearestZ]
    exact polar_bounds_min_abs_le_abs hZOrdered hZ.1 hZ.2
  have hNearestXNonneg : 0≤nearestX := by
    dsimp [nearestX,polarBoundsMinAbs]
    exact le_max_left _ _
  have hNearestZNonneg : 0≤nearestZ := by
    dsimp [nearestZ,polarBoundsMinAbs]
    exact le_max_left _ _
  have hVerticalSq := polar_bounds_square_sound hVerticalOrdered hK.1 hK.2
  have hVerticalSqLower :
      (verticalSqLower:ℝ)/1000000≤k^2 := by
    simpa only [verticalSqLower,polarCxxIntervalSquare] using
      hVerticalSq.1
  have hVerticalSqNonneg : 0≤verticalSqLower := by
    dsimp [verticalSqLower,polarCxxIntervalSquare,polarBoundsSquareLower]
    have hmin : 0≤polarBoundsMinAbs frame.vertical.lo frame.vertical.hi := by
      unfold polarBoundsMinAbs
      exact le_max_left _ _
    rw [polar_cxx_down_of_nonneg _ _ (by positivity) (by norm_num)]
    exact Int.ediv_nonneg (by positivity) (by norm_num)
  have hOffsetSqRound := polar_cxx_down_scaled_quotient_lower
    (nearestX^2+nearestZ^2) 1000000 (by norm_num)
  have hOffsetSqLower :
      (offsetSqLower:ℝ)/1000000≤
        (nearestX:ℝ)^2/1000000^2+(nearestZ:ℝ)^2/1000000^2 := by
    dsimp [offsetSqLower] at hOffsetSqRound ⊢
    norm_num at hOffsetSqRound ⊢
    nlinarith [hOffsetSqRound]
  have hPerpendicularRound := polar_cxx_down_scaled_quotient_lower
    (verticalSqLower*offsetSqLower) 1000000 (by norm_num)
  have hPerpendicularLower :
      (perpendicularSqLower:ℝ)/1000000≤
        ((verticalSqLower:ℝ)/1000000)*((offsetSqLower:ℝ)/1000000) := by
    dsimp [perpendicularSqLower] at hPerpendicularRound ⊢
    norm_num at hPerpendicularRound ⊢
    nlinarith [hPerpendicularRound]
  have hRadiusRound := polar_cxx_up_scaled_quotient_upper
    (sphereRadius^2) 1000000 (by norm_num)
  have hRadiusUpper :
      (sphereRadius:ℝ)^2/1000000^2≤(radiusSqUpper:ℝ)/1000000 := by
    dsimp [radiusSqUpper] at hRadiusRound ⊢
    norm_num at hRadiusRound ⊢
    nlinarith [hRadiusRound]
  have hBranch' : radiusSqUpper≤perpendicularSqLower := by
    exact hBranch
  exact fast_sphere_section_skip_sound
    radiusSqUpper perpendicularSqLower verticalSqLower offsetSqLower
    nearestX nearestZ (sphereRadius:ℝ) x z k p u
    hNearestXNonneg hNearestZNonneg hNearestX hNearestZ
    hVerticalSqNonneg hVerticalSqLower hOffsetSqLower
    hPerpendicularLower hRadiusUpper hBranch'

end OrourkeSofa
