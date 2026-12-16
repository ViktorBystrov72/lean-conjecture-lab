import ConnectedChordBridge
import NoFloorSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OrourkeSofa

noncomputable def polarCxxCenteredOrigin (origin : K4Point)
    (rows : PolarCxxRealRow × PolarCxxRealRow) : K4Point :=
  (origin.1+(rows.1.x+rows.2.x)/2,
   (origin.2.1+(rows.1.y+rows.2.y)/2,
    origin.2.2+(rows.1.z+rows.2.z)/2))

/-- A strict two-wing pose of a compact connected body supplies the ordered
wall contacts and the no-floor placement box, provided the pose is in the
specified low-polar frame. This composes the connected-core contact theorem,
the entrance-square material coordinates, the exact rigid affine equations,
and the two-contact placement enclosure. -/
theorem connected_k4_strict_pose_polar_no_floor_placement_certificate
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbodyCompact : IsCompact body) (hbodyConnected : IsConnected body)
    (time : ℝ) (motion : ℝ × X → K4Point) (hmotion : Continuous motion)
    (hcorridor : ∀ x, x ∈ body → motion (time,x) ∈ k4CorridorRegion)
    (hlower : ∃ x ∈ body, motion (time,x) ∈ k4LowerStrictWing)
    (hupper : ∃ x ∈ body, motion (time,x) ∈ k4UpperStrictWing)
    (materialX materialY materialZ : X → ℝ)
    (hentranceSquare : ∀ x, x ∈ body →
      0 ≤ materialX x ∧ materialX x ≤ 1 ∧
      0 ≤ materialZ x ∧ materialZ x ≤ 1)
    (advance pitch vertical : PolarCxxInterval) (u p k : ℝ)
    (hs : 0<u+p) (hk : 0≤k)
    (hunit : u^2+k^2+p^2=1)
    (hadvance : polarCxxContains advance u)
    (hpitch : polarCxxContains pitch p)
    (hvertical : polarCxxContains vertical k)
    (hadvancePos : 0<advance.lo) (hverticalPos : 0<vertical.lo)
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
    ∃ origin a b tau zeta,
      (∀ x, x ∈ body → motion (time,x) =
        (origin.1+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).x,
         (origin.2.1+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).y,
          origin.2.2+(polarCxxLowPolarMaterialDisplacement u p k
            (materialX x) (materialY x) (materialZ x)).z))) ∧
      a ∈ body ∧ b ∈ body ∧
      motion (time,a) ∈ k4LowerWall ∧ motion (time,b) ∈ k4UpperWall ∧
      motion (time,b) ∈ connectedComponentIn
        ((fun x => motion (time,x)) '' body ∩ k4CoreRegion) (motion (time,a)) ∧
      PolarCxxWallRangesContract advance pitch vertical
        (motion (time,a)).2.1 (motion (time,a)).2.2
        (motion (time,b)).1 (motion (time,b)).2.1 ∧
      u+p<773/1000 ∧
      tau=(polarCxxCenteredOrigin origin (polarCxxRealLowPolarRows u p k)).2.1-
        (k/u)*(polarCxxCenteredOrigin origin (polarCxxRealLowPolarRows u p k)).1-1 ∧
      zeta=(polarCxxCenteredOrigin origin (polarCxxRealLowPolarRows u p k)).2.2-
        (p/k)*((polarCxxCenteredOrigin origin (polarCxxRealLowPolarRows u p k)).2.1-3) ∧
      polarCxxContains
        (polarCxxAllPlacementsWithoutFloor
          (polarCxxEncloseLowPolarFrame advance pitch vertical)).crossing tau ∧
      polarCxxContains
        (polarCxxAllPlacementsWithoutFloor
          (polarCxxEncloseLowPolarFrame advance pitch vertical)).level zeta := by
  obtain ⟨origin,hpose⟩ := hpolarPose
  obtain ⟨a,b,ha,hb,hLowerWall,hUpperWall,hComponent,hRanges,hTilt⟩ :=
    connected_k4_strict_pose_polar_chord_certificate
      hbodyCompact hbodyConnected time motion hmotion hcorridor hlower hupper
      materialX materialY materialZ hentranceSquare advance pitch vertical u p k
      hs hk hunit hadvance hpitch hvertical hverticalLo hsumLo hgammaX hgammaZ
      ⟨origin,hpose⟩
  let rows := polarCxxRealLowPolarRows u p k
  let frameExact := polarCxxRealLowPolarPlacementFrame u p k
  let centered := polarCxxCenteredOrigin origin rows
  let tau := centered.2.1-(k/u)*centered.1-1
  let zeta := centered.2.2-(p/k)*(centered.2.1-3)
  let lowerPoint := motion (time,a)
  let upperPoint := motion (time,b)
  let va0 := materialX a-1/2
  let va1 := materialZ a-1/2
  let sa := materialY a
  let vb0 := materialX b-1/2
  let vb1 := materialZ b-1/2
  let sb := materialY b
  let ya := lowerPoint.2.1
  let yb := upperPoint.2.1
  let xb := upperPoint.1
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
  have hva0 : -1/2≤va0 ∧ va0≤1/2 := by
    dsimp [va0]
    constructor <;> linarith [hSquareA.1,hSquareA.2.1]
  have hva1 : -1/2≤va1 ∧ va1≤1/2 := by
    dsimp [va1]
    constructor <;> linarith [hSquareA.2.2.1,hSquareA.2.2.2]
  have hvb0 : -1/2≤vb0 ∧ vb0≤1/2 := by
    dsimp [vb0]
    constructor <;> linarith [hSquareB.1,hSquareB.2.1]
  have hvb1 : -1/2≤vb1 ∧ vb1≤1/2 := by
    dsimp [vb1]
    constructor <;> linarith [hSquareB.2.2.1,hSquareB.2.2.2]
  have hu : 0<u := by
    have hpositive : 0<(advance.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hadvancePos) (by norm_num)
    exact lt_of_lt_of_le hpositive hadvance.1
  have hkPos : 0<k := by
    have hpositive : 0<(vertical.lo:ℝ)/1000000 :=
      div_pos (by exact_mod_cast hverticalPos) (by norm_num)
    exact lt_of_lt_of_le hpositive hvertical.1
  have hcross0 : frameExact.crossing0=rows.1.y-(k/u)*rows.1.x := by
    simp [frameExact,rows,polarCxxRealLowPolarPlacementFrame]
  have hcross1 : frameExact.crossing1=rows.2.y-(k/u)*rows.2.x := by
    simp [frameExact,rows,polarCxxRealLowPolarPlacementFrame]
  have hlevel0 : frameExact.level0=rows.1.z-(p/k)*rows.1.y := by
    simp [frameExact,rows,polarCxxRealLowPolarPlacementFrame]
  have hlevel1 : frameExact.level1=rows.2.z-(p/k)*rows.2.y := by
    simp [frameExact,rows,polarCxxRealLowPolarPlacementFrame]
  have hcenteredPose (x : X) (hx : x∈body) :
      motion (time,x) =
        (centered.1+u*materialY x+rows.1.x*(materialX x-1/2)+
            rows.2.x*(materialZ x-1/2),
         (centered.2.1+k*materialY x+rows.1.y*(materialX x-1/2)+
            rows.2.y*(materialZ x-1/2),
          centered.2.2+p*materialY x+rows.1.z*(materialX x-1/2)+
            rows.2.z*(materialZ x-1/2))) := by
    rw [hpose x hx]
    simp [centered,polarCxxCenteredOrigin,rows,
      polarCxxLowPolarMaterialDisplacement,polarCxxRealRowLinearCombination]
    ring_nf
    trivial
  have hWAx : lowerPoint.1=
      centered.1+u*sa+rows.1.x*va0+rows.2.x*va1 := by
    have h := congrArg (fun q : K4Point => q.1) (hcenteredPose a ha)
    simpa [lowerPoint,sa,va0,va1] using h
  have hWAy : ya=
      centered.2.1+k*sa+rows.1.y*va0+rows.2.y*va1 := by
    have h := congrArg (fun q : K4Point => q.2.1) (hcenteredPose a ha)
    simpa [lowerPoint,ya,sa,va0,va1] using h
  have hWBx : xb=
      centered.1+u*sb+rows.1.x*vb0+rows.2.x*vb1 := by
    have h := congrArg (fun q : K4Point => q.1) (hcenteredPose b hb)
    simpa [upperPoint,xb,sb,vb0,vb1] using h
  have hWBy : yb=
      centered.2.1+k*sb+rows.1.y*vb0+rows.2.y*vb1 := by
    have h := congrArg (fun q : K4Point => q.2.1) (hcenteredPose b hb)
    simpa [upperPoint,yb,sb,vb0,vb1] using h
  have hWBz : upperPoint.2.2=
      centered.2.2+p*sb+rows.1.z*vb0+rows.2.z*vb1 := by
    have h := congrArg (fun q : K4Point => q.2.2) (hcenteredPose b hb)
    simpa [upperPoint,sb,vb0,vb1] using h
  have hax : (0:ℝ)=centered.1+u*sa+rows.1.x*va0+rows.2.x*va1 := by
    calc
      _ = lowerPoint.1 := hLowerCoordinates.1.symm
      _ = _ := hWAx
  have hbz : (1:ℝ)=centered.2.2+p*sb+rows.1.z*vb0+rows.2.z*vb1 := by
    calc
      _ = upperPoint.2.2 := hUpperCoordinates.2.2.2.2.symm
      _ = _ := hWBz
  have hcontactEquations := polarCxxRigidPose_two_wall_contact_equations
    rows.1 rows.2 frameExact.crossing0 frameExact.crossing1
    frameExact.level0 frameExact.level1 u k p
    centered.1 centered.2.1 centered.2.2 tau zeta
    sa sb va0 va1 vb0 vb1 ya yb xb hu hkPos
    hcross0 hcross1 hlevel0 hlevel1 rfl rfl
    hax hWAy hWBx hWBy hbz
  have hverticalOnePlusPos :
      0<(polarCxxIntervalAdd ⟨1000000,1000000⟩ vertical).lo := by
    change 0<1000000+vertical.lo
    omega
  have hframe := polarCxxEncloseLowPolarFrame_sound
    advance pitch vertical u p k hadvance hpitch hvertical
    hadvancePos hverticalPos hverticalOnePlusPos
  rcases hframe with ⟨_,_,_,_,_,_,hCross0,hCross1,hLevel0,hLevel1⟩
  have hPlacement := polarCxxAllPlacementsWithoutFloor_contains_from_two_wall_contacts
    (polarCxxEncloseLowPolarFrame advance pitch vertical) frameExact
    u k p tau zeta va0 va1 vb0 vb1 ya yb xb
    hadvance hvertical hpitch hCross0 hCross1 hLevel0 hLevel1
    hadvancePos hverticalPos hva0 hva1 hvb0 hvb1
    ⟨hLowerCoordinates.2.1,hLowerCoordinates.2.2.1⟩
    ⟨hUpperCoordinates.2.2.1,hUpperCoordinates.2.2.2.1⟩
    ⟨hUpperCoordinates.1,hUpperCoordinates.2.1⟩
    hcontactEquations.1 hcontactEquations.2.1 hcontactEquations.2.2
  refine ⟨origin,a,b,tau,zeta,hpose,ha,hb,hLowerWall,hUpperWall,hComponent,
    hRanges,hTilt,?_,?_,hPlacement.1,hPlacement.2⟩
  · rfl
  · rfl

end OrourkeSofa
