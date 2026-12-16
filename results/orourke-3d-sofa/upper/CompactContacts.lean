import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

namespace OrourkeSofa

open Filter
open Topology

abbrev CorridorPoint := ℝ × (ℝ × ℝ)

def lowerWallWindow : Set CorridorPoint :=
  ({0} : Set ℝ) ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 1)

def upperWallWindow : Set CorridorPoint :=
  (Set.Icc 0 1) ×ˢ (Set.Icc 5 6 ×ˢ ({1} : Set ℝ))

def floorSupportWindow : Set CorridorPoint :=
  (Set.univ : Set ℝ) ×ˢ (Set.Icc 0 6 ×ˢ ({0} : Set ℝ))

theorem isClosed_lowerWallWindow : IsClosed lowerWallWindow := by
  exact isClosed_singleton.prod (isClosed_Icc.prod isClosed_Icc)

theorem isClosed_upperWallWindow : IsClosed upperWallWindow := by
  exact isClosed_Icc.prod (isClosed_Icc.prod isClosed_singleton)

theorem isClosed_floorSupportWindow : IsClosed floorSupportWindow := by
  exact isClosed_univ.prod (isClosed_Icc.prod isClosed_singleton)

noncomputable def compactBodyMinimum {X : Type*} (height : ℝ × X → ℝ)
    (body : Set X) (t : ℝ) : ℝ :=
  sInf ((fun x => height (t, x)) '' body)

/-- The minimum world height of a compact body varies continuously with a
continuous pose, so translating this minimum to zero gives a continuous
normalization along the entire time interval. -/
theorem continuous_compactBodyMinimum
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (height : ℝ × X → ℝ)
    (hheight : Continuous height) :
    Continuous (fun t => compactBodyMinimum height body t) := by
  change Continuous (fun t => sInf ((fun x => height (t, x)) '' body))
  have huncurry : Continuous (fun q : ℝ × X => height (q.1, q.2)) := hheight
  exact hbody.continuous_sInf (f := fun t x => height (t, x)) huncurry

/-- Compactness gives a material point attaining the minimum height at every
pose, and the previous theorem makes that support move continuously. -/
theorem compactBodyMinimum_attained
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (hne : body.Nonempty)
    (height : ℝ × X → ℝ) (hheight : Continuous height) (t : ℝ) :
    ∃ point ∈ body,
      height (t, point) = compactBodyMinimum height body t ∧
      ∀ x ∈ body, compactBodyMinimum height body t ≤ height (t, x) := by
  let f : X → ℝ := fun x => height (t, x)
  have hf : Continuous f := by
    exact hheight.comp (continuous_const.prodMk continuous_id)
  obtain ⟨point, hpoint, hmin⟩ := hbody.exists_isMinOn hne hf.continuousOn
  have hleast : IsLeast (f '' body) (f point) := by
    refine ⟨⟨point, hpoint, rfl⟩, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hmin hx
  have hinf : sInf (f '' body) = f point := hleast.csInf_eq
  refine ⟨point, hpoint, ?_, ?_⟩
  · simpa [compactBodyMinimum, f] using hinf.symm
  · intro x hx
    change sInf (f '' body) ≤ f x
    rw [hinf]
    exact hmin hx

def floorNormalizedMotion {X : Type*} (motion : ℝ × X → CorridorPoint)
    (minimumHeight : ℝ → ℝ) : ℝ × X → CorridorPoint := fun q =>
  ((motion q).1, ((motion q).2.1, (motion q).2.2 - minimumHeight q.1))

noncomputable def compactFloorNormalize {X : Type*} (body : Set X)
    (motion : ℝ × X → CorridorPoint) : ℝ × X → CorridorPoint :=
  floorNormalizedMotion motion (fun t =>
    compactBodyMinimum (fun q => (motion q).2.2) body t)

theorem continuous_floorNormalizedMotion
    {X : Type*} [TopologicalSpace X]
    (motion : ℝ × X → CorridorPoint) (hmotion : Continuous motion)
    (minimumHeight : ℝ → ℝ) (hminimum : Continuous minimumHeight) :
    Continuous (floorNormalizedMotion motion minimumHeight) := by
  have hminimumPair : Continuous (fun q : ℝ × X => minimumHeight q.1) :=
    hminimum.comp continuous_fst
  change Continuous (fun q : ℝ × X =>
    ((motion q).1, ((motion q).2.1, (motion q).2.2 - minimumHeight q.1)))
  exact hmotion.fst.prodMk
    (hmotion.snd.fst.prodMk (hmotion.snd.snd.sub hminimumPair))

theorem continuous_compactFloorNormalize
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body)
    (motion : ℝ × X → CorridorPoint) (hmotion : Continuous motion) :
    Continuous (compactFloorNormalize body motion) := by
  let height : ℝ × X → ℝ := fun q => (motion q).2.2
  have hheight : Continuous height := hmotion.snd.snd
  have hminimum : Continuous (fun t => compactBodyMinimum height body t) :=
    continuous_compactBodyMinimum hbody height hheight
  simpa [compactFloorNormalize, floorNormalizedMotion, height] using
    continuous_floorNormalizedMotion motion hmotion
      (fun t => compactBodyMinimum height body t) hminimum

/-- With all world y-coordinates in `[0,6]`, translating a compact body's
minimum z-coordinate to zero supplies the normalized `z=0` placement point. -/
theorem compactFloorNormalize_has_floor_support
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {body : Set X} (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → CorridorPoint) (hmotion : Continuous motion) (t : ℝ)
    (hy : ∀ x ∈ body, 0 ≤ (motion (t, x)).2.1 ∧ (motion (t, x)).2.1 ≤ 6) :
    ∃ x ∈ body, compactFloorNormalize body motion (t, x) ∈ floorSupportWindow := by
  let height : ℝ × X → ℝ := fun q => (motion q).2.2
  have hheight : Continuous height := hmotion.snd.snd
  obtain ⟨x, hx, hminEq, _⟩ :=
    compactBodyMinimum_attained hbody hne height hheight t
  refine ⟨x, hx, ?_⟩
  simp [compactFloorNormalize, floorNormalizedMotion, floorSupportWindow,
    compactBodyMinimum, height, hminEq, hy x hx]

/-- If a pose is already in the nonnegative z half-space and has vertical
span at most one, floor normalization keeps the whole body in `[0,1]`. -/
theorem compactFloorNormalize_preserves_unit_z_slab
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {body : Set X} (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → CorridorPoint) (hmotion : Continuous motion) (t : ℝ)
    (hzNonneg : ∀ x ∈ body, 0 ≤ (motion (t, x)).2.2)
    (hspan : ∀ x ∈ body,
      (motion (t, x)).2.2 ≤ compactBodyMinimum (fun q => (motion q).2.2) body t + 1) :
    ∀ x ∈ body,
      0 ≤ (compactFloorNormalize body motion (t, x)).2.2 ∧
      (compactFloorNormalize body motion (t, x)).2.2 ≤ 1 := by
  let height : ℝ × X → ℝ := fun q => (motion q).2.2
  have hheight : Continuous height := hmotion.snd.snd
  obtain ⟨xmin, hxmin, hminEq, hminAll⟩ :=
    compactBodyMinimum_attained hbody hne height hheight t
  have hminimumNonneg : 0 ≤ compactBodyMinimum height body t := by
    rw [← hminEq]
    exact hzNonneg xmin hxmin
  intro x hx
  constructor
  · simp [compactFloorNormalize, floorNormalizedMotion]
    exact hminAll x hx
  · simp [compactFloorNormalize, floorNormalizedMotion]
    have h := hspan x hx
    linarith

private theorem compact_motion_closed_contact_limit
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] {body : Set X} (hbody : IsCompact body)
    {times : ℕ → ℝ} {t0 : ℝ}
    (htimes : Tendsto times atTop (𝓝 t0))
    (motion : ℝ × X → Y) (hmotion : Continuous motion)
    (target : Set Y) (htarget : IsClosed target)
    (points : ℕ → X) (hpoints : ∀ n, points n ∈ body)
    (hcontacts : ∀ n, motion (times n, points n) ∈ target) :
    ∃ point ∈ body, motion (t0, point) ∈ target := by
  obtain ⟨point, hpoint, subsequence, hsubsequence, hpointLimit⟩ :=
    hbody.tendsto_subseq hpoints
  have htimeLimit : Tendsto (fun n => times (subsequence n)) atTop (𝓝 t0) :=
    htimes.comp hsubsequence.tendsto_atTop
  have hpairLimit :
      Tendsto (fun n => (times (subsequence n), points (subsequence n)))
        atTop (𝓝 (t0, point)) :=
    htimeLimit.prodMk_nhds hpointLimit
  have hmotionLimit :
      Tendsto (fun n => motion (times (subsequence n), points (subsequence n)))
        atTop (𝓝 (motion (t0, point))) :=
    hmotion.tendsto (t0, point) |>.comp hpairLimit
  have hfrequently :
      ∀ᶠ n : ℕ in atTop,
        motion (times (subsequence n), points (subsequence n)) ∈ target :=
    Filter.Eventually.of_forall (fun n => hcontacts (subsequence n))
  exact ⟨point, hpoint, htarget.mem_of_tendsto hmotionLimit hfrequently⟩

/-- If material points of a compact body meet three closed world constraints
along poses converging to a boundary time, subsequential limits give all
three contacts at that same limiting pose. The three material limits may be
chosen independently. -/
theorem compact_motion_three_contact_limits
    {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] {body : Set X} (hbody : IsCompact body)
    {times : ℕ → ℝ} {t0 : ℝ}
    (htimes : Tendsto times atTop (𝓝 t0))
    (motion : ℝ × X → Y) (hmotion : Continuous motion)
    (first second third : Set Y)
    (hfirst : IsClosed first) (hsecond : IsClosed second) (hthird : IsClosed third)
    (a b c : ℕ → X)
    (ha : ∀ n, a n ∈ body) (hb : ∀ n, b n ∈ body) (hc : ∀ n, c n ∈ body)
    (hfirstContact : ∀ n, motion (times n, a n) ∈ first)
    (hsecondContact : ∀ n, motion (times n, b n) ∈ second)
    (hthirdContact : ∀ n, motion (times n, c n) ∈ third) :
    ∃ a0 b0 c0, a0 ∈ body ∧ b0 ∈ body ∧ c0 ∈ body ∧
      motion (t0, a0) ∈ first ∧ motion (t0, b0) ∈ second ∧
      motion (t0, c0) ∈ third := by
  obtain ⟨a0, ha0, hfirst0⟩ := compact_motion_closed_contact_limit
    hbody htimes motion hmotion first hfirst a ha hfirstContact
  obtain ⟨b0, hb0, hsecond0⟩ := compact_motion_closed_contact_limit
    hbody htimes motion hmotion second hsecond b hb hsecondContact
  obtain ⟨c0, hc0, hthird0⟩ := compact_motion_closed_contact_limit
    hbody htimes motion hmotion third hthird c hc hthirdContact
  exact ⟨a0, b0, c0, ha0, hb0, hc0, hfirst0, hsecond0, hthird0⟩

/-- Closed corridor-wall contacts at nearby strict poses survive at a
one-wing boundary of a compact, continuously moved body. The inputs assert
the contacts at each approximating pose; this theorem supplies the limiting
material points and their exact boundary coordinates. -/
theorem compact_motion_k4_boundary_contacts
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {body : Set X} (hbody : IsCompact body)
    {times : ℕ → ℝ} {t0 : ℝ}
    (htimes : Tendsto times atTop (𝓝 t0))
    (motion : ℝ × X → CorridorPoint) (hmotion : Continuous motion)
    (lower upper floor : ℕ → X)
    (hlower : ∀ n, lower n ∈ body) (hupper : ∀ n, upper n ∈ body)
    (hfloor : ∀ n, floor n ∈ body)
    (hlowerContact : ∀ n, motion (times n, lower n) ∈ lowerWallWindow)
    (hupperContact : ∀ n, motion (times n, upper n) ∈ upperWallWindow)
    (hfloorContact : ∀ n, motion (times n, floor n) ∈ floorSupportWindow) :
    ∃ a b c, a ∈ body ∧ b ∈ body ∧ c ∈ body ∧
      motion (t0, a) ∈ lowerWallWindow ∧
      motion (t0, b) ∈ upperWallWindow ∧
      motion (t0, c) ∈ floorSupportWindow := by
  exact compact_motion_three_contact_limits hbody htimes motion hmotion
    lowerWallWindow upperWallWindow floorSupportWindow
    isClosed_lowerWallWindow isClosed_upperWallWindow isClosed_floorSupportWindow
    lower upper floor hlower hupper hfloor hlowerContact hupperContact hfloorContact

end OrourkeSofa
