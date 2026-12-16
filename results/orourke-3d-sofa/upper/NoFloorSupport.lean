import WingAperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OrourkeSofa

/-- Initial placement box for the no-floor-support variant of the polar
integrator. The upper z-wall contact alone gives `zeta ∈ [1-r,1+r]`; the
standard integrator also intersects this with the extra `z=0` support and
uses `[1-r,r]`. -/
def polarCxxAllPlacementsWithoutFloor
    (frame : PolarCxxLowPolarPlacementFrame) : PolarCxxPlacementBox :=
  let crossingRadius := polarCxxRadius frame.crossing0 frame.crossing1
  let levelRadius := polarCxxRadius frame.level0 frame.level1 +
    polarCxxEndpointMagnitude
      (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
        frame.vertical)
  ⟨⟨4000000-(polarCxxIntervalDiv frame.vertical frame.advance).hi-crossingRadius,
      crossingRadius⟩,
    ⟨1000000-levelRadius,1000000+levelRadius⟩⟩

/-- A single rigid affine pose turns the lower x-wall and upper z-wall
contacts into the two-contact placement equations. No third point is used. -/
theorem polarCxxRigidPose_two_wall_contact_equations
    (row0 row1 : PolarCxxRealRow)
    (crossing0 crossing1 level0 level1 u k p ox oy oz tau zeta
      sa sb va0 va1 vb0 vb1 ya yb xb : ℝ)
    (hu : 0<u) (hk : 0<k)
    (hcross0 : crossing0=row0.y-(k/u)*row0.x)
    (hcross1 : crossing1=row1.y-(k/u)*row1.x)
    (hlevel0 : level0=row0.z-(p/k)*row0.y)
    (hlevel1 : level1=row1.z-(p/k)*row1.y)
    (htau : tau=oy-(k/u)*ox-1)
    (hzeta : zeta=oz-(p/k)*(oy-3))
    (hax : (0:ℝ)=ox+u*sa+row0.x*va0+row1.x*va1)
    (hay : ya=oy+k*sa+row0.y*va0+row1.y*va1)
    (hbx : xb=ox+u*sb+row0.x*vb0+row1.x*vb1)
    (hby : yb=oy+k*sb+row0.y*vb0+row1.y*vb1)
    (hbz : (1:ℝ)=oz+p*sb+row0.z*vb0+row1.z*vb1) :
    tau+crossing0*va0+crossing1*va1=ya-1 ∧
    tau+crossing0*vb0+crossing1*vb1=yb-1-(k/u)*xb ∧
    zeta+level0*vb0+level1*vb1=1-(p/k)*(yb-3) := by
  have hu0 : u≠0 := ne_of_gt hu
  have hk0 : k≠0 := ne_of_gt hk
  have haProjection :
      ya-(k/u)*(0:ℝ)=oy-(k/u)*ox+
        (row0.y-(k/u)*row0.x)*va0+(row1.y-(k/u)*row1.x)*va1 := by
    rw [hax,hay]
    field_simp [hu0]
    ring
  have hbProjection :
      yb-(k/u)*xb=oy-(k/u)*ox+
        (row0.y-(k/u)*row0.x)*vb0+(row1.y-(k/u)*row1.x)*vb1 := by
    rw [hbx,hby]
    field_simp [hu0]
    ring
  have hbHeightProjection :
      (1:ℝ)-(p/k)*yb=oz-(p/k)*oy+
        (row0.z-(p/k)*row0.y)*vb0+(row1.z-(p/k)*row1.y)*vb1 := by
    rw [hbz,hby]
    field_simp [hk0]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [htau,hcross0,hcross1]
    linarith [haProjection]
  · rw [htau,hcross0,hcross1]
    linarith [hbProjection]
  · rw [hzeta,hlevel0,hlevel1]
    linarith [hbHeightProjection]

/-- The ordered lower x-wall and upper z-wall contacts bound the crossing
coordinate and the level coordinate without a point on `z=0`. -/
theorem polarCxxTwoWallContacts_bound_no_floor_translation
    (gτ0 gτ1 gζ0 gζ1 u k p τ ζ
      va0 va1 vb0 vb1 ya yb xb : ℝ)
    (hu : 0<u) (hk : 0<k)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6) (hxb : 0≤xb ∧ xb≤1)
    (hτa : τ+gτ0*va0+gτ1*va1=ya-1)
    (hτb : τ+gτ0*vb0+gτ1*vb1=yb-1-(k/u)*xb)
    (hζb : ζ+gζ0*vb0+gζ1*vb1=1-(p/k)*(yb-3)) :
    4-k/u-(|gτ0|+|gτ1|)/2≤τ ∧
    τ≤(|gτ0|+|gτ1|)/2 ∧
    1-(|gζ0|+|gζ1|)/2-3*|p/k|≤ζ ∧
    ζ≤1+(|gζ0|+|gζ1|)/2+3*|p/k| := by
  have hτaOffset := polarCxxAffineSquareOffset_bound gτ0 gτ1 va0 va1 hva0 hva1
  have hτbOffset := polarCxxAffineSquareOffset_bound gτ0 gτ1 vb0 vb1 hvb0 hvb1
  have hζbOffset := polarCxxAffineSquareOffset_bound gζ0 gζ1 vb0 vb1 hvb0 hvb1
  have hApos : 0<k/u := div_pos hk hu
  have hxbA : (k/u)*xb≤k/u := by
    calc
      (k/u)*xb ≤ (k/u)*1 := mul_le_mul_of_nonneg_left hxb.2 hApos.le
      _ = k/u := by ring
  have hτbFloor : 4-k/u≤yb-1-(k/u)*xb := by linarith
  have hybAbs : |yb-3|≤3 := abs_le.mpr ⟨by linarith [hyb.1],by linarith [hyb.2]⟩
  have hpitchDrift : |(p/k)*(yb-3)|≤3*|p/k| := by
    rw [abs_mul]
    calc
      |p/k| * |yb-3| ≤ |p/k| * 3 :=
        mul_le_mul_of_nonneg_left hybAbs (abs_nonneg (p/k))
      _ = 3*|p/k| := by ring
  have hτaAbs := (abs_le.mp hτaOffset)
  have hτbAbs := (abs_le.mp hτbOffset)
  have hζbAbs := (abs_le.mp hζbOffset)
  have hpitchDriftAbs := abs_le.mp hpitchDrift
  refine ⟨?_,?_,?_,?_⟩
  · have hoffset := hτbAbs.2
    linarith [hτb,hτbFloor]
  · have hoffset := hτaAbs.1
    linarith [hτa,hya.2]
  · have hoffset := hζbAbs.2
    linarith [hζb,hpitchDriftAbs.2]
  · have hoffset := hζbAbs.1
    linarith [hζb,hpitchDriftAbs.1]

/-- The no-floor integer placement box contains every translation satisfying
the two-contact bounds. This mirrors the C++ interval endpoints, including
the extra one in the upper level endpoint. -/
theorem polarCxxAllPlacementsWithoutFloor_contains_supported_translation
    (frame : PolarCxxLowPolarPlacementFrame)
    (u k p tauGrad0 tauGrad1 zetaGrad0 zetaGrad1 tau0 zeta0 : ℝ)
    (hu : polarCxxContains frame.advance u)
    (hk : polarCxxContains frame.vertical k)
    (hp : polarCxxContains frame.pitch p)
    (hTau0 : polarCxxContains frame.crossing0 tauGrad0)
    (hTau1 : polarCxxContains frame.crossing1 tauGrad1)
    (hZeta0 : polarCxxContains frame.level0 zetaGrad0)
    (hZeta1 : polarCxxContains frame.level1 zetaGrad1)
    (hadvancePos : 0 < frame.advance.lo) (hverticalPos : 0 < frame.vertical.lo)
    (htauLo : 4-k/u-(|tauGrad0|+|tauGrad1|)/2 ≤ tau0)
    (htauHi : tau0 ≤ (|tauGrad0|+|tauGrad1|)/2)
    (hzetaLo : 1-(|zetaGrad0|+|zetaGrad1|)/2-3*|p/k| ≤ zeta0)
    (hzetaHi : zeta0 ≤ 1+(|zetaGrad0|+|zetaGrad1|)/2+3*|p/k|) :
    polarCxxContains (polarCxxAllPlacementsWithoutFloor frame).crossing tau0 ∧
      polarCxxContains (polarCxxAllPlacementsWithoutFloor frame).level zeta0 := by
  let ratio := polarCxxIntervalDiv frame.vertical frame.advance
  let crossingRadius := polarCxxRadius frame.crossing0 frame.crossing1
  let levelRadius := polarCxxRadius frame.level0 frame.level1+
    polarCxxEndpointMagnitude
      (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
        frame.vertical)
  have hratio := polarCxxIntervalDiv_sound frame.vertical frame.advance k u
    hk hu hadvancePos
  have hcrossRadius := polarCxxRadius_ge_half_abs_sum
    frame.crossing0 frame.crossing1 tauGrad0 tauGrad1 hTau0 hTau1
  have hlevelRadiusBase := polarCxxRadius_ge_half_abs_sum
    frame.level0 frame.level1 zetaGrad0 zetaGrad1 hZeta0 hZeta1
  have hthree : polarCxxContains ⟨3000000,3000000⟩ 3 := by
    norm_num [polarCxxContains]
  have hthreePitch := polarCxxIntervalMul_sound ⟨3000000,3000000⟩ frame.pitch
    3 p hthree hp
  have hdrift := polarCxxIntervalDiv_sound
    (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch) frame.vertical
    (3*p) k hthreePitch hk hverticalPos
  have hkPos : 0 < k := by
    have hscaled : 0 < (frame.vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    linarith [hk.1]
  have hAbsPOverK : |p/k|=|p|/k := by rw [abs_div,abs_of_pos hkPos]
  have hAbsThree : |(3:ℝ)*p/k| = 3*|p/k| := by
    calc
      |(3:ℝ)*p/k| = |3*p|/k := by rw [abs_div,abs_of_pos hkPos]
      _ = (3*|p|)/k := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      _ = 3*(|p|/k) := by ring
      _ = 3*|p/k| := by rw [hAbsPOverK]
  have hdriftAbs := polarCxxEndpointMagnitude_ge_abs
    (polarCxxIntervalDiv (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch)
      frame.vertical) ((3:ℝ)*p/k) hdrift
  have hlevelRadiusBound :
      (|zetaGrad0|+|zetaGrad1|)/2+3*|p/k| ≤ (levelRadius:ℝ)/1000000 := by
    dsimp [levelRadius]
    rw [Int.cast_add]
    have hsum := add_le_add hlevelRadiusBase hdriftAbs
    rw [hAbsThree] at hsum
    calc
      _ ≤ (polarCxxRadius frame.level0 frame.level1 : ℝ)/1000000 +
          (polarCxxEndpointMagnitude
            (polarCxxIntervalDiv
              (polarCxxIntervalMul ⟨3000000,3000000⟩ frame.pitch) frame.vertical) : ℝ)/1000000 := hsum
      _ = _ := by ring
  have hCrossLoFormula :
      ((polarCxxAllPlacementsWithoutFloor frame).crossing.lo:ℝ)/1000000 =
        4-(ratio.hi:ℝ)/1000000-(crossingRadius:ℝ)/1000000 := by
    change ((4000000-(polarCxxIntervalDiv frame.vertical frame.advance).hi-
      polarCxxRadius frame.crossing0 frame.crossing1 : ℤ) : ℝ)/1000000 = _
    push_cast
    ring
  have hCrossHiFormula :
      ((polarCxxAllPlacementsWithoutFloor frame).crossing.hi:ℝ)/1000000 =
        (crossingRadius:ℝ)/1000000 := by
    change ((polarCxxRadius frame.crossing0 frame.crossing1:ℤ):ℝ)/1000000 = _
    rfl
  have hLevelLoFormula :
      ((polarCxxAllPlacementsWithoutFloor frame).level.lo:ℝ)/1000000 =
        1-(levelRadius:ℝ)/1000000 := by
    change ((1000000-levelRadius:ℤ):ℝ)/1000000 = _
    push_cast
    ring
  have hLevelHiFormula :
      ((polarCxxAllPlacementsWithoutFloor frame).level.hi:ℝ)/1000000 =
        1+(levelRadius:ℝ)/1000000 := by
    change ((1000000+levelRadius:ℤ):ℝ)/1000000 = _
    push_cast
    ring
  constructor
  · constructor
    · rw [hCrossLoFormula]
      linarith [hratio.2,hcrossRadius,htauLo]
    · rw [hCrossHiFormula]
      exact htauHi.trans hcrossRadius
  · constructor
    · rw [hLevelLoFormula]
      linarith [hlevelRadiusBound,hzetaLo]
    · rw [hLevelHiFormula]
      linarith [hzetaHi,hlevelRadiusBound]

/-- The no-floor initial box follows from the actual ordered lower and upper
wall contacts, with no third material point on `z=0`. -/
theorem polarCxxAllPlacementsWithoutFloor_contains_from_two_wall_contacts
    (frame : PolarCxxLowPolarPlacementFrame)
    (frameExact : PolarCxxRealLowPolarPlacementFrame)
    (u k p tau zeta : ℝ)
    (va0 va1 vb0 vb1 ya yb xb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 frameExact.crossing0)
    (hcross1 : polarCxxContains frame.crossing1 frameExact.crossing1)
    (hlevel0 : polarCxxContains frame.level0 frameExact.level0)
    (hlevel1 : polarCxxContains frame.level1 frameExact.level1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6)
    (hxb : 0≤xb ∧ xb≤1)
    (hτa : tau+frameExact.crossing0*va0+frameExact.crossing1*va1=ya-1)
    (hτb : tau+frameExact.crossing0*vb0+frameExact.crossing1*vb1=
      yb-1-(k/u)*xb)
    (hζb : zeta+frameExact.level0*vb0+frameExact.level1*vb1=
      1-(p/k)*(yb-3)) :
    polarCxxContains (polarCxxAllPlacementsWithoutFloor frame).crossing tau ∧
      polarCxxContains (polarCxxAllPlacementsWithoutFloor frame).level zeta := by
  have hu : 0<u := by
    have hpositive : 0<(frame.advance.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hadvancePos) (by norm_num)
    exact lt_of_lt_of_le hpositive hadvance.1
  have hk : 0<k := by
    have hpositive : 0<(frame.vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    exact lt_of_lt_of_le hpositive hvertical.1
  have hbounds := polarCxxTwoWallContacts_bound_no_floor_translation
    frameExact.crossing0 frameExact.crossing1 frameExact.level0 frameExact.level1
    u k p tau zeta va0 va1 vb0 vb1 ya yb xb hu hk
    hva0 hva1 hvb0 hvb1 hya hyb hxb hτa hτb hζb
  exact polarCxxAllPlacementsWithoutFloor_contains_supported_translation
    frame u k p frameExact.crossing0 frameExact.crossing1
    frameExact.level0 frameExact.level1 tau zeta
    hadvance hvertical hpitch hcross0 hcross1 hlevel0 hlevel1
    hadvancePos hverticalPos hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2

/-- The same translation survives the source support and no-floor strip
pruning when each generated range encloses its exact contact constraint. -/
theorem polarCxxNoFloorWallSupportedPlacementPruning_retains_point
    (frame : PolarCxxLowPolarPlacementFrame)
    (frameExact : PolarCxxRealLowPolarPlacementFrame)
    (supports : List PolarCxxPlacementSupport)
    (strips : List PolarCxxPlacementStrip) (result : PolarCxxPlacementBox)
    (u k p tau zeta : ℝ)
    (va0 va1 vb0 vb1 ya yb xb : ℝ)
    (hadvance : polarCxxContains frame.advance u)
    (hvertical : polarCxxContains frame.vertical k)
    (hpitch : polarCxxContains frame.pitch p)
    (hcross0 : polarCxxContains frame.crossing0 frameExact.crossing0)
    (hcross1 : polarCxxContains frame.crossing1 frameExact.crossing1)
    (hlevel0 : polarCxxContains frame.level0 frameExact.level0)
    (hlevel1 : polarCxxContains frame.level1 frameExact.level1)
    (hadvancePos : 0<frame.advance.lo) (hverticalPos : 0<frame.vertical.lo)
    (hva0 : -1/2≤va0 ∧ va0≤1/2) (hva1 : -1/2≤va1 ∧ va1≤1/2)
    (hvb0 : -1/2≤vb0 ∧ vb0≤1/2) (hvb1 : -1/2≤vb1 ∧ vb1≤1/2)
    (hya : 0≤ya ∧ ya≤1) (hyb : 5≤yb ∧ yb≤6) (hxb : 0≤xb ∧ xb≤1)
    (hτa : tau+frameExact.crossing0*va0+frameExact.crossing1*va1=ya-1)
    (hτb : tau+frameExact.crossing0*vb0+frameExact.crossing1*vb1=
      yb-1-(k/u)*xb)
    (hζb : zeta+frameExact.level0*vb0+frameExact.level1*vb1=
      1-(p/k)*(yb-3))
    (hprune : polarCxxApplyPlacementPruning
      (polarCxxAllPlacementsWithoutFloor frame) supports strips = result)
    (hsupports : ∀ support ∈ supports,
      polarCxxPlacementSupportPointwise tau zeta support)
    (hstrips : ∀ strip ∈ strips,
      polarCxxPlacementStripPointwise tau zeta strip) :
    polarCxxContains result.crossing tau ∧ polarCxxContains result.level zeta := by
  have hinitial := polarCxxAllPlacementsWithoutFloor_contains_from_two_wall_contacts
    frame frameExact u k p tau zeta va0 va1 vb0 vb1 ya yb xb
    hadvance hvertical hpitch hcross0 hcross1 hlevel0 hlevel1
    hadvancePos hverticalPos hva0 hva1 hvb0 hvb1 hya hyb hxb hτa hτb hζb
  exact polarCxxApplyPlacementPruning_retains_point
    (polarCxxAllPlacementsWithoutFloor frame) supports strips result tau zeta
    hinitial.1 hinitial.2 hprune hsupports hstrips

theorem no_floor_residual_caps_below_trial :
    (2319929 : ℝ) / 1000000 < 58/25 ∧
    (2319955 : ℝ) / 1000000 < 58/25 ∧
    (2319853 : ℝ) / 1000000 < 58/25 := by
  norm_num

end OrourkeSofa
