import ConnectedCore
import WingAperture
import Mathlib.Tactic.Linarith

namespace OrourkeSofa

def PolarCxxWallRangesContract
    (advance pitch vertical : PolarCxxInterval)
    (lowerY lowerZ upperX upperY : ℝ) : Prop :=
  let tiltSum := polarCxxPolarChordTiltSum advance pitch
  let xWeight := polarCxxPolarChordXWeight advance pitch vertical
  let zWeight := polarCxxPolarChordZWeight advance pitch vertical
  let required := polarCxxPolarChordRequiredFromTiltSum tiltSum
  required ≤ xWeight.hi+zWeight.hi ∧
    (((max 0 (5000000-polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000 ≤ lowerY) ∧
    lowerZ ≤ (((1000000-polarCxxPolarChordZMin required xWeight.hi zWeight.hi : ℤ) : ℝ)/1000000) ∧
    (((polarCxxPolarChordXMin required zWeight.hi xWeight.hi : ℤ) : ℝ)/1000000 ≤ upperX) ∧
    upperY ≤ (((min 6000000
      (1000000+polarCxxPolarChordYMax tiltSum.lo xWeight.hi zWeight.hi) : ℤ) : ℝ)/1000000)

/-- Translation cancels from the exact low-polar rigid-pose map, leaving the
same low-polar linear combination applied to the material displacement. -/
theorem polarCxxLowPolarAffine_displacement
    (u p k ox oy oz xa ya za xb yb zb : ℝ)
    (worldA worldB : K4Point)
    (hA : worldA =
      (ox+(polarCxxLowPolarMaterialDisplacement u p k xa ya za).x,
       (oy+(polarCxxLowPolarMaterialDisplacement u p k xa ya za).y,
        oz+(polarCxxLowPolarMaterialDisplacement u p k xa ya za).z)))
    (hB : worldB =
      (ox+(polarCxxLowPolarMaterialDisplacement u p k xb yb zb).x,
       (oy+(polarCxxLowPolarMaterialDisplacement u p k xb yb zb).y,
        oz+(polarCxxLowPolarMaterialDisplacement u p k xb yb zb).z))) :
    worldB.1-worldA.1 =
        (polarCxxLowPolarMaterialDisplacement u p k (xb-xa) (yb-ya) (zb-za)).x ∧
    worldB.2.1-worldA.2.1 =
        (polarCxxLowPolarMaterialDisplacement u p k (xb-xa) (yb-ya) (zb-za)).y ∧
    worldB.2.2-worldA.2.2 =
        (polarCxxLowPolarMaterialDisplacement u p k (xb-xa) (yb-ya) (zb-za)).z := by
  constructor
  · rw [hA,hB]
    simp [polarCxxLowPolarMaterialDisplacement,polarCxxRealRowLinearCombination]
    ring
  · constructor
    · rw [hA,hB]
      simp [polarCxxLowPolarMaterialDisplacement,polarCxxRealRowLinearCombination]
      ring
    · rw [hA,hB]
      simp [polarCxxLowPolarMaterialDisplacement,polarCxxRealRowLinearCombination]
      ring

/-- Compose the connected-core contact theorem with the exact low-polar
material-frame calculation. The only motion-specific algebraic premise is the
rigid-pose displacement law for the fixed entrance material coordinates. -/
theorem connected_k4_strict_pose_polar_chord_certificate
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (time : ℝ) (motion : ℝ × X → K4Point) (hmotion : Continuous motion)
    (hcorridor : ∀ x, x ∈ body → motion (time,x) ∈ k4CorridorRegion)
    (hlower : ∃ x ∈ body, motion (time,x) ∈ k4LowerStrictWing)
    (hupper : ∃ x ∈ body, motion (time,x) ∈ k4UpperStrictWing)
    (materialX materialY materialZ : X → ℝ)
    (hentranceSquare : ∀ x ∈ body,
      0 ≤ materialX x ∧ materialX x ≤ 1 ∧
      0 ≤ materialZ x ∧ materialZ x ≤ 1)
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (hs : 0<u+p) (hk : 0≤k)
    (hunit : u^2+k^2+p^2=1)
    (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p)
    (hvertical : polarCxxContains vertical k)
    (hverticalLo : 0≤vertical.lo)
    (hsumLo : 0<(polarCxxPolarChordTiltSum advance pitch).lo)
    (hgammaX : 0<1-u*(u+p)/(1+k))
    (hgammaZ : 0<1-p*(u+p)/(1+k))
    (hpolarPose : ∃ origin : K4Point, ∀ x, x ∈ body →
      motion (time,x) =
        (origin.1+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).x,
         (origin.2.1+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).y,
          origin.2.2+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).z))) :
    ∃ a b, a ∈ body ∧ b ∈ body ∧
      motion (time,a) ∈ k4LowerWall ∧ motion (time,b) ∈ k4UpperWall ∧
      motion (time,b) ∈ connectedComponentIn
        ((fun x => motion (time,x)) '' body ∩ k4CoreRegion) (motion (time,a)) ∧
      PolarCxxWallRangesContract advance pitch vertical
        (motion (time,a)).2.1 (motion (time,a)).2.2
        (motion (time,b)).1 (motion (time,b)).2.1 ∧
      u+p<773/1000 := by
  obtain ⟨a,b,ha,hb,hLowerWall,hUpperWall,hComponent⟩ :=
    continuous_k4_strict_pose_has_ordered_contacts hbodyCompact hbodyConnected
      time motion hmotion hcorridor hlower hupper
  let lowerPoint := motion (time,a)
  let upperPoint := motion (time,b)
  have hLowerCoordinates :
      lowerPoint.1=0 ∧ 0≤lowerPoint.2.1 ∧ lowerPoint.2.1≤1 ∧
        0≤lowerPoint.2.2 ∧ lowerPoint.2.2≤1 := by
    have h := hLowerWall
    simp [k4LowerWall] at h
    rcases h with ⟨hx,hlo,hhi⟩
    exact ⟨hx,(Prod.mk_le_mk.mp hlo).1,(Prod.mk_le_mk.mp hhi).1,
      (Prod.mk_le_mk.mp hlo).2,(Prod.mk_le_mk.mp hhi).2⟩
  have hUpperCoordinates :
      0≤upperPoint.1 ∧ upperPoint.1≤1 ∧
        5≤upperPoint.2.1 ∧ upperPoint.2.1≤6 ∧ upperPoint.2.2=1 := by
    have h := hUpperWall
    simp [k4UpperWall] at h
    rcases h with ⟨hx,hy,hz⟩
    exact ⟨hx.1,hx.2,hy.1,hy.2,hz⟩
  have hSquareA := hentranceSquare a ha
  have hSquareB := hentranceSquare b hb
  have hxA : 0≤materialX a ∧ materialX a≤1 := ⟨hSquareA.1,hSquareA.2.1⟩
  have hxB : 0≤materialX b ∧ materialX b≤1 := ⟨hSquareB.1,hSquareB.2.1⟩
  have hzA : 0≤materialZ a ∧ materialZ a≤1 := ⟨hSquareA.2.2.1,hSquareA.2.2.2⟩
  have hzB : 0≤materialZ b ∧ materialZ b≤1 := ⟨hSquareB.2.2.1,hSquareB.2.2.2⟩
  obtain ⟨origin,hpose⟩ := hpolarPose
  have hworldDisplacement : ∀ a b, a ∈ body → b ∈ body →
      (motion (time,b)).1-(motion (time,a)).1 =
        (polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).x ∧
      (motion (time,b)).2.1-(motion (time,a)).2.1 =
        (polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).y ∧
      (motion (time,b)).2.2-(motion (time,a)).2.2 =
        (polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).z := by
    intro a b ha hb
    exact polarCxxLowPolarAffine_displacement u p k
      origin.1 origin.2.1 origin.2.2
      (materialX a) (materialY a) (materialZ a)
      (materialX b) (materialY b) (materialZ b)
      (motion (time,a)) (motion (time,b)) (hpose a ha) (hpose b hb)
  have hdx : |materialX b-materialX a|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [hSquareA.1,hSquareA.2.1,hSquareB.1,hSquareB.2.1]
  have hdz : |materialZ b-materialZ a|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith [hSquareA.2.2.1,hSquareA.2.2.2,
      hSquareB.2.2.1,hSquareB.2.2.2]
  let Xw := upperPoint.1-lowerPoint.1
  let Yw := upperPoint.2.1-lowerPoint.2.1
  let Zw := upperPoint.2.2-lowerPoint.2.2
  let lowerY := lowerPoint.2.1
  let lowerZ := lowerPoint.2.2
  let upperX := upperPoint.1
  let upperY := upperPoint.2.1
  have hX1 : Xw≤1 := by dsimp [Xw]; linarith [hLowerCoordinates.1,hUpperCoordinates.2.1]
  have hY : 4≤Yw := by dsimp [Yw]; linarith [hLowerCoordinates.2.2.1,hUpperCoordinates.2.2.1]
  have hZ1 : Zw≤1 := by dsimp [Zw]; linarith [hLowerCoordinates.2.2.2,hUpperCoordinates.2.2.2]
  have hX0 : 0≤Xw := by dsimp [Xw]; linarith [hLowerCoordinates.1,hUpperCoordinates.1]
  have hYhi : Yw≤6 := by dsimp [Yw]; linarith [hLowerCoordinates.2.1,hUpperCoordinates.2.2.2.1]
  have hZ0 : 0≤Zw := by dsimp [Zw]; linarith [hLowerCoordinates.2.2.2.2,hUpperCoordinates.2.2.2.2]
  have hXeq : Xw=upperX := by dsimp [Xw,upperX]; linarith [hLowerCoordinates.1]
  have hYeq : Yw=upperY-lowerY := by rfl
  have hZeq : Zw=1-lowerZ := by dsimp [Zw,lowerZ]; linarith [hUpperCoordinates.2.2.2.2]
  have hlowerY : 0≤lowerY ∧ lowerY≤1 := by
    dsimp [lowerY]
    exact ⟨hLowerCoordinates.2.1,hLowerCoordinates.2.2.1⟩
  have hupperY : 5≤upperY ∧ upperY≤6 := by
    dsimp [upperY]
    exact ⟨hUpperCoordinates.2.2.1,hUpperCoordinates.2.2.2.1⟩
  have hworld := hworldDisplacement a b ha hb
  have hworldChord :
      Xw=(polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).x ∧
      Yw=(polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).y ∧
      Zw=(polarCxxLowPolarMaterialDisplacement u p k
          (materialX b-materialX a) (materialY b-materialY a)
          (materialZ b-materialZ a)).z := by
    exact ⟨hworld.1,hworld.2.1,hworld.2.2⟩
  have htilt := polarCxxLowPolarMaterialChord_tilt_bounds
    u p k (materialX b-materialX a) (materialY b-materialY a)
    (materialZ b-materialZ a) Xw Yw Zw hs hk hunit hgammaX hgammaZ
    hdx hdz hX1 hY hZ1 hworldChord
  have hRanges := polarCxxPolarChordSourceRanges_from_entrance_square_points
    advance pitch vertical u p k
    (materialX a) (materialX b) (materialY a) (materialY b)
    (materialZ a) (materialZ b) Xw Yw Zw lowerY lowerZ upperX upperY
    hs hunit hk hadvance hpitch hvertical hverticalLo hsumLo hgammaX hgammaZ
    hxA hxB hzA hzB hX0 hX1 hY hYhi hZ0 hZ1 hlowerY hupperY
    hXeq hYeq hZeq hworldChord
  refine ⟨a,b,ha,hb,hLowerWall,hUpperWall,hComponent,?_,htilt.2.2⟩
  simpa [PolarCxxWallRangesContract,lowerY,lowerZ,upperX,upperY] using hRanges

end OrourkeSofa
