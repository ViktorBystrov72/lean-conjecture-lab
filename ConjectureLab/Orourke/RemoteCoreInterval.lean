module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OrourkeSofa.RemoteCoreInterval

open Filter

/-- The lower world-height support of a compact material body under a
continuous motion. -/
noncomputable def bodyMinY {X : Type*} (body : Set X)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sInf ((fun p => (motion (t, p)).2.1) '' body)

/-- The upper world-height support of a compact material body under a
continuous motion. -/
noncomputable def bodyMaxY {X : Type*} (body : Set X)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sSup ((fun p => (motion (t, p)).2.1) '' body)

/-- Compactness makes both world-height extrema continuous in time. -/
theorem continuous_bodyMinY
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (motion : ℝ × X → ℝ × (ℝ × ℝ))
    (hmotion : Continuous motion) :
    Continuous (fun t => bodyMinY body motion t) := by
  change Continuous (fun t => sInf ((fun p => (motion (t, p)).2.1) '' body))
  exact hbody.continuous_sInf (f := fun t p => (motion (t, p)).2.1)
    hmotion.snd.fst

theorem continuous_bodyMaxY
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (motion : ℝ × X → ℝ × (ℝ × ℝ))
    (hmotion : Continuous motion) :
    Continuous (fun t => bodyMaxY body motion t) := by
  change Continuous (fun t => sSup ((fun p => (motion (t, p)).2.1) '' body))
  exact hbody.continuous_sSup (f := fun t p => (motion (t, p)).2.1)
    hmotion.snd.fst

/-- Each compact nonempty material body has attained lower and upper height
supports at every pose, and all material points lie between them. -/
theorem bodyY_extrema_attained
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (hmotion : Continuous motion) (t : ℝ) :
    ∃ pmin pmax, pmin ∈ body ∧ pmax ∈ body ∧
      (motion (t, pmin)).2.1 = bodyMinY body motion t ∧
      (motion (t, pmax)).2.1 = bodyMaxY body motion t ∧
      (∀ p ∈ body, bodyMinY body motion t ≤ (motion (t, p)).2.1) ∧
      (∀ p ∈ body, (motion (t, p)).2.1 ≤ bodyMaxY body motion t) := by
  let f : X → ℝ := fun p => (motion (t, p)).2.1
  have hf : Continuous f := by
    exact hmotion.snd.fst.comp (continuous_const.prodMk continuous_id)
  obtain ⟨pmin, hpmin, hmin⟩ := hbody.exists_isMinOn hne hf.continuousOn
  obtain ⟨pmax, hpmax, hmax⟩ := hbody.exists_isMaxOn hne hf.continuousOn
  have hleast : IsLeast (f '' body) (f pmin) := by
    refine ⟨⟨pmin, hpmin, rfl⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact hmin hp
  have hgreatest : IsGreatest (f '' body) (f pmax) := by
    refine ⟨⟨pmax, hpmax, rfl⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact hmax hp
  have hminEq : f pmin = bodyMinY body motion t := by
    simpa [bodyMinY, f] using hleast.csInf_eq.symm
  have hmaxEq : f pmax = bodyMaxY body motion t := by
    simpa [bodyMaxY, f] using hgreatest.csSup_eq.symm
  refine ⟨pmin, pmax, hpmin, hpmax, ?_, ?_, ?_, ?_⟩
  · exact hminEq
  · exact hmaxEq
  · intro p hp
    rw [← hminEq]
    exact hmin hp
  · intro p hp
    rw [← hmaxEq]
    exact hmax hp

/-!
The height-range argument behind the central straight-arm interval.  The
application to a rigid passage takes `lo` and `hi` to be the minimum and
maximum world heights of the compact body at each time.
-/

/-- If a continuous height range moves from the entrance arm to the exit arm
and its width stays below the clear middle length, then at an interior time
the whole range lies strictly inside the middle-arm heights, with an explicit
margin. -/
theorem central_height_interval
    (M D : ℝ) (hM : 0 < M) (hD : D < M)
    (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hordered : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, hi t - lo t ≤ D)
    (hentry : hi 0 ≤ 1) (hexit : M + 1 ≤ lo 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      1 + (M - D) / 2 ≤ lo t ∧ hi t ≤ M + 1 - (M - D) / 2 ∧
      1 < lo t ∧ hi t < M + 1 := by
  let center : ℝ → ℝ := fun t => (lo t + hi t) / 2
  have hcenter : Continuous center := by
    dsimp [center]
    fun_prop
  have hstart : center 0 ≤ 1 := by
    dsimp [center]
    have h := hordered 0 (by simp)
    linarith
  have hend : M + 1 ≤ center 1 := by
    dsimp [center]
    have h := hordered 1 (by norm_num)
    linarith
  have hleft : center 0 ≤ (M + 2) / 2 := by linarith [hstart, hM]
  have hright : (M + 2) / 2 ≤ center 1 := by linarith [hend, hM]
  have hmidpoint : (M + 2) / 2 ∈ center '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (a := 0) (b := 1) (f := center)
      (by norm_num) hcenter.continuousOn ⟨hleft, hright⟩
  obtain ⟨t, ht, hct⟩ := hmidpoint
  have ht0 : 0 < t := by
    by_contra hnot
    have htle : t ≤ 0 := le_of_not_gt hnot
    have hteq : t = 0 := le_antisymm htle ht.1
    subst t
    dsimp [center] at hct
    dsimp [center] at hstart
    linarith [hstart, hM]
  have ht1 : t < 1 := by
    by_contra hnot
    have htge : 1 ≤ t := le_of_not_gt hnot
    have hteq : t = 1 := le_antisymm ht.2 htge
    subst t
    dsimp [center] at hct
    dsimp [center] at hend
    linarith [hend, hM]
  have htmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht0, le_of_lt ht1⟩
  have hspan' := hspan t htmem
  have hcenter' : (lo t + hi t) / 2 = (M + 2) / 2 := by
    dsimp [center] at hct
    exact hct
  have hlo' : 1 + (M - D) / 2 ≤ lo t := by
    nlinarith [hspan', hcenter']
  have hhi' : hi t ≤ M + 1 - (M - D) / 2 := by
    nlinarith [hspan', hcenter']
  have hmargin : 0 < (M - D) / 2 := by linarith
  have hlo_strict : 1 < lo t := by linarith
  have hhi_strict : hi t < M + 1 := by linarith
  exact ⟨t, ⟨ht0, ht1⟩, hlo', hhi', hlo_strict, hhi_strict⟩

/-- Continuity upgrades the forced central pose to a nonempty open time
interval on which the full height range stays strictly between the two turns.
The interval is explicitly contained in the passage parameter interval. -/
theorem central_height_open_interval
    (M D : ℝ) (hM : 0 < M) (hD : D < M)
    (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hordered : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, hi t - lo t ≤ D)
    (hentry : hi 0 ≤ 1) (hexit : M + 1 ≤ lo 1) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε),
        s ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < lo s ∧ hi s < M + 1 := by
  obtain ⟨t, ht, _, _, hlo_t, hhi_t⟩ :=
    central_height_interval M D hM hD lo hi hlo hhi hordered hspan hentry hexit
  have hlow_eventually :=
    hlo.continuousAt.eventually (Ioi_mem_nhds hlo_t)
  have hhigh_eventually :=
    hhi.continuousAt.eventually (Iio_mem_nhds hhi_t)
  have hboth := hlow_eventually.and hhigh_eventually
  obtain ⟨ε₀, hε₀, hnear⟩ := (Metric.eventually_nhds_iff).1 hboth
  have hright : t < 1 := ht.2
  let ε := min ε₀ (min t (1 - t))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min hε₀ (lt_min ht.1 (by linarith))
  refine ⟨t, ht, ε, hε, ?_⟩
  intro s hs
  have hdist : dist s t < ε₀ := by
    have hεs : |s - t| < ε := by
      rw [abs_lt]
      constructor <;> dsimp [ε] at * <;> linarith [hs.1, hs.2]
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hεs (min_le_left _ _)
  have htime : s ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · have hεleft : ε ≤ t := by
        dsimp [ε]
        exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hs.1]
    · have hεright : ε ≤ 1 - t := by
        dsimp [ε]
        exact le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [hs.2]
  exact ⟨htime, hnear hdist⟩

/-- Select the last time the body touches the lower-arm height before the
first upper-arm height crossing.  Between these two boundary times every
height is strictly inside the straight-arm interval.  This construction does
not assume monotone motion. -/
theorem middle_arm_transition_interval
    (M D : ℝ) (hM : 0 < M) (hD : D < M)
    (lo hi : ℝ → ℝ)
    (hlo : Continuous lo) (hhi : Continuous hi)
    (hordered : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, hi t - lo t ≤ D)
    (hentry : hi 0 ≤ 1) (hexit : M + 1 ≤ hi 1) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      lo a = 1 ∧ hi a ≤ 1 + D ∧ M + 1 - D ≤ lo b ∧ hi b = M + 1 ∧
      ∀ t ∈ Set.Ioo a b, 1 < lo t ∧ hi t < M + 1 := by
  have hstart : hi 0 < M + 1 := by linarith
  let upperHits : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ hi ⁻¹' {M + 1}
  have hupperClosed : IsClosed upperHits := by
    dsimp [upperHits]
    exact isClosed_Icc.inter (isClosed_singleton.preimage hhi)
  have hupperCompact : IsCompact upperHits :=
    isCompact_Icc.of_isClosed_subset hupperClosed Set.inter_subset_left
  have hupperNonempty : (M + 1) ∈ hi '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (a := 0) (b := 1) (f := hi) (by norm_num)
      hhi.continuousOn ⟨le_of_lt hstart, hexit⟩
  obtain ⟨b₀, hb₀I, hb₀eq⟩ := hupperNonempty
  have hb₀ : b₀ ∈ upperHits := by
    change b₀ ∈ Set.Icc (0 : ℝ) 1 ∧ b₀ ∈ hi ⁻¹' {M + 1}
    exact ⟨hb₀I, by simp [hb₀eq]⟩
  obtain ⟨b, hb, hbMin⟩ :=
    hupperCompact.exists_isMinOn ⟨b₀, hb₀⟩ continuousOn_id
  have hbMin' : ∀ x ∈ upperHits, b ≤ x := by
    intro x hx
    exact (isMinOn_iff.mp hbMin) x hx
  have hbParts : b ∈ Set.Icc (0 : ℝ) 1 ∧ hi b = M + 1 := by
    change b ∈ Set.Icc (0 : ℝ) 1 ∧ b ∈ hi ⁻¹' {M + 1} at hb
    exact ⟨hb.1, by simpa using hb.2⟩
  have hbpos : 0 < b := by
    have hbNe : b ≠ 0 := by
      intro hbeq
      subst b
      linarith [hbParts.2]
    exact lt_of_le_of_ne hbParts.1.1 (Ne.symm hbNe)
  have hhi_lt_before : ∀ t ∈ Set.Ioo (0 : ℝ) b, hi t < M + 1 := by
    intro t ht
    by_contra hnot
    have hge : M + 1 ≤ hi t := le_of_not_gt hnot
    have heqImage : M + 1 ∈ hi '' Set.Icc (0 : ℝ) t :=
      intermediate_value_Icc (a := 0) (b := t) (f := hi) ht.1.le
        hhi.continuousOn ⟨le_of_lt hstart, hge⟩
    obtain ⟨c, hcI, hceq⟩ := heqImage
    have hcUpper : c ∈ upperHits := by
      change c ∈ Set.Icc (0 : ℝ) 1 ∧ c ∈ hi ⁻¹' {M + 1}
      refine ⟨⟨hcI.1, le_trans hcI.2 (le_of_lt ht.2) |>.trans hbParts.1.2⟩, ?_⟩
      simp [hceq]
    have hbc := hbMin' c hcUpper
    linarith [hcI.2, ht.2]
  let lowerHits : Set ℝ := Set.Icc (0 : ℝ) b ∩ lo ⁻¹' Set.Iic 1
  have hlowerClosed : IsClosed lowerHits := by
    dsimp [lowerHits]
    exact isClosed_Icc.inter (isClosed_Iic.preimage hlo)
  have hlowerCompact : IsCompact lowerHits :=
    isCompact_Icc.of_isClosed_subset hlowerClosed Set.inter_subset_left
  have hlo0 : lo 0 ≤ 1 := le_trans (hordered 0 (by norm_num)) hentry
  have hzero : (0 : ℝ) ∈ lowerHits := by
    change (0 : ℝ) ∈ Set.Icc (0 : ℝ) b ∧ lo 0 ∈ Set.Iic 1
    exact ⟨⟨le_rfl, hbParts.1.1⟩, hlo0⟩
  obtain ⟨a, ha, haMax⟩ :=
    hlowerCompact.exists_isMaxOn ⟨0, hzero⟩ continuousOn_id
  have haMax' : ∀ x ∈ lowerHits, x ≤ a := by
    intro x hx
    exact (isMaxOn_iff.mp haMax) x hx
  have haParts : a ∈ Set.Icc (0 : ℝ) b ∧ lo a ≤ 1 := by
    change a ∈ Set.Icc (0 : ℝ) b ∧ a ∈ lo ⁻¹' Set.Iic 1 at ha
    exact ⟨ha.1, ha.2⟩
  have hspanB := hspan b hbParts.1
  have hloB : M + 1 - D ≤ lo b := by
    rw [hbParts.2] at hspanB
    linarith
  have hloB_strict : 1 < lo b := by linarith [hD, hloB]
  have hab : a < b := by
    by_contra hnot
    have hba : b ≤ a := le_of_not_gt hnot
    have habEq : a = b := le_antisymm haParts.1.2 hba
    rw [habEq] at haParts
    linarith [hloB_strict, haParts.2]
  have haEq : lo a = 1 := by
    rcases lt_or_eq_of_le haParts.2 with halt | heq
    · have hcross : 1 ∈ lo '' Set.Icc a b :=
        intermediate_value_Icc (a := a) (b := b) (f := lo) (le_of_lt hab)
          hlo.continuousOn ⟨le_of_lt halt, hloB_strict.le⟩
      obtain ⟨c, hcI, hceq⟩ := hcross
      have hcLower : c ∈ lowerHits := by
        change c ∈ Set.Icc (0 : ℝ) b ∧ lo c ∈ Set.Iic 1
        have hle1 : lo c ≤ 1 := by simp [hceq]
        exact ⟨⟨le_trans haParts.1.1 hcI.1, hcI.2⟩, hle1⟩
      have hca := haMax' c hcLower
      have hac : a < c := by
        by_contra hnot'
        have hca' : c ≤ a := le_of_not_gt hnot'
        have hcaEq : c = a := le_antisymm hca' hcI.1
        rw [hcaEq] at hceq
        linarith
      linarith
    · exact heq
  have hspanA := hspan a ⟨haParts.1.1, le_trans haParts.1.2 hbParts.1.2⟩
  have hhiA : hi a ≤ 1 + D := by rw [haEq] at hspanA; linarith
  have hinside : ∀ t ∈ Set.Ioo a b, 1 < lo t ∧ hi t < M + 1 := by
    intro t ht
    have hlo_t : 1 < lo t := by
      by_contra hnot
      have hle : lo t ≤ 1 := le_of_not_gt hnot
      have htLower : t ∈ lowerHits := by
        change t ∈ Set.Icc (0 : ℝ) b ∧ lo t ∈ Set.Iic 1
        exact ⟨⟨le_trans haParts.1.1 ht.1.le, ht.2.le⟩, hle⟩
      have hta := haMax' t htLower
      linarith [ht.1]
    have ht0b : t ∈ Set.Ioo (0 : ℝ) b :=
      ⟨lt_of_le_of_lt haParts.1.1 ht.1, ht.2⟩
    exact ⟨hlo_t, hhi_lt_before t ht0b⟩
  exact ⟨a, b, haParts.1.1, hab, hbParts.1.2, haEq, hhiA, hloB,
    hbParts.2, hinside⟩

/-- The three clauses of the standard two-turn corridor predicate. -/
def inCorridor (M x y z : ℝ) : Prop :=
      (x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1) ∨
      (0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ M + 1 ∧ 0 ≤ z ∧ z ≤ 1) ∨
      (0 ≤ x ∧ x ≤ 1 ∧ M + 1 ≤ y ∧ y ≤ M + 2 ∧ 0 ≤ z)
/-- At heights strictly between the two corner cubes, corridor membership
forces both transverse coordinates into the unit middle square. -/
theorem corridor_middle_slice
    {M x y z : ℝ} (hcorr : inCorridor M x y z)
    (hyLower : 1 < y) (hyUpper : y < M + 1) :
    0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 := by
  rcases hcorr with hlow | hmiddle | hup
  · rcases hlow with ⟨_, _, hy, _, hz⟩
    exact False.elim (by linarith)
  · rcases hmiddle with ⟨hx0, hx1, _, _, hz0, hz1⟩
    exact ⟨hx0, hx1, hz0, hz1⟩
  · rcases hup with ⟨_, _, hy, _, _⟩
    exact False.elim (by linarith)

/-! The next result applies the height argument to an actual compact body
under a continuous world-coordinate motion. -/

/-- A compact body whose height span is at most `D < M` must spend a nonempty
open interval wholly inside the straight arm.  Hence every body point has
both transverse coordinates in `[0,1]` throughout that interval.  The
coordinate-span hypothesis follows for rigid motions from the material
diameter bound. -/
theorem compact_body_central_core_interval
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (hmotion : Continuous motion)
    (M D : ℝ) (hM : 0 < M) (hD : D < M)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body, ∀ q ∈ body,
      (motion (t, p)).2.1 - (motion (t, q)).2.1 ≤ D)
    (hentry : ∀ p ∈ body, (motion (0, p)).2.1 ≤ 1)
    (hexit : ∀ p ∈ body, M + 1 ≤ (motion (1, p)).2.1)
    (hcorridor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body,
      inCorridor M (motion (t, p)).1 (motion (t, p)).2.1
        (motion (t, p)).2.2) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ ε > 0,
      ∀ s ∈ Set.Ioo (t - ε) (t + ε),
        s ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ p ∈ body,
          1 < (motion (s, p)).2.1 ∧ (motion (s, p)).2.1 < M + 1 ∧
          0 ≤ (motion (s, p)).1 ∧ (motion (s, p)).1 ≤ 1 ∧
          0 ≤ (motion (s, p)).2.2 ∧ (motion (s, p)).2.2 ≤ 1 := by
  let lo : ℝ → ℝ := fun t => bodyMinY body motion t
  let hi : ℝ → ℝ := fun t => bodyMaxY body motion t
  have hlo : Continuous lo := by
    dsimp [lo]
    exact continuous_bodyMinY hbody motion hmotion
  have hhi : Continuous hi := by
    dsimp [hi]
    exact continuous_bodyMaxY hbody motion hmotion
  have hordered : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t := by
    intro t ht
    obtain ⟨pmin, pmax, hpmin, hpmax, hminEq, hmaxEq, hminAll, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion t
    have h := hminAll pmax hpmax
    change bodyMinY body motion t ≤ bodyMaxY body motion t
    rw [hmaxEq] at h
    exact h
  have hwidth : ∀ t ∈ Set.Icc (0 : ℝ) 1, hi t - lo t ≤ D := by
    intro t ht
    obtain ⟨pmin, pmax, hpmin, hpmax, hminEq, hmaxEq, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion t
    change bodyMaxY body motion t - bodyMinY body motion t ≤ D
    rw [← hmaxEq, ← hminEq]
    exact hspan t ht pmax hpmax pmin hpmin
  have hentry' : hi 0 ≤ 1 := by
    obtain ⟨_, pmax, _, hpmax, _, hmaxEq, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion 0
    change bodyMaxY body motion 0 ≤ 1
    rw [← hmaxEq]
    exact hentry pmax hpmax
  have hexit' : M + 1 ≤ lo 1 := by
    obtain ⟨pmin, _, hpmin, _, hminEq, _, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion 1
    change M + 1 ≤ bodyMinY body motion 1
    rw [← hminEq]
    exact hexit pmin hpmin
  obtain ⟨t, ht, ε, hε, hinterval⟩ := central_height_open_interval
    M D hM hD lo hi hlo hhi hordered hwidth hentry' hexit'
  refine ⟨t, ht, ε, hε, ?_⟩
  intro s hs
  obtain ⟨htime, hlo_s, hhi_s⟩ := hinterval s hs
  have htime' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨htime.1.le, htime.2.le⟩
  refine ⟨htime', ?_⟩
  intro p hp
  obtain ⟨_, _, _, _, _, _, hminAll, hmaxAll⟩ :=
    bodyY_extrema_attained hbody hne motion hmotion s
  have hyLower : 1 < (motion (s, p)).2.1 :=
    lt_of_lt_of_le hlo_s (by simpa [lo] using hminAll p hp)
  have hyUpper : (motion (s, p)).2.1 < M + 1 :=
    lt_of_le_of_lt (by simpa [hi] using hmaxAll p hp) hhi_s
  have hcorr := hcorridor s htime' p hp
  exact ⟨hyLower, hyUpper, corridor_middle_slice hcorr hyLower hyUpper⟩

/-- Every passage contains a connected interval of poses in which the same
body lies in both orthogonal unit slabs.  The interval starts at a point of
height one in the lower elbow and ends at a point of height `M+1` in the upper
elbow.  This is the orientation-space bridge between the two turns. -/
theorem compact_body_double_slab_bridge
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (hmotion : Continuous motion)
    (M D : ℝ) (hM : 0 < M) (hD : D < M)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body, ∀ q ∈ body,
      (motion (t, p)).2.1 - (motion (t, q)).2.1 ≤ D)
    (hentry : ∀ p ∈ body, (motion (0, p)).2.1 ≤ 1)
    (hexit : ∀ p ∈ body, M + 1 ≤ (motion (1, p)).2.1)
    (hcorridor : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body,
      inCorridor M (motion (t, p)).1 (motion (t, p)).2.1
        (motion (t, p)).2.2) :
    ∃ a b p₀ p₁, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      p₀ ∈ body ∧ (motion (a, p₀)).2.1 = 1 ∧
      p₁ ∈ body ∧ (motion (b, p₁)).2.1 = M + 1 ∧
      ∀ t ∈ Set.Icc a b, ∀ p ∈ body,
        1 ≤ (motion (t, p)).2.1 ∧ (motion (t, p)).2.1 ≤ M + 1 ∧
        0 ≤ (motion (t, p)).1 ∧ (motion (t, p)).1 ≤ 1 ∧
        0 ≤ (motion (t, p)).2.2 ∧ (motion (t, p)).2.2 ≤ 1 := by
  let lo : ℝ → ℝ := fun t => bodyMinY body motion t
  let hi : ℝ → ℝ := fun t => bodyMaxY body motion t
  have hlo : Continuous lo := by
    dsimp [lo]
    exact continuous_bodyMinY hbody motion hmotion
  have hhi : Continuous hi := by
    dsimp [hi]
    exact continuous_bodyMaxY hbody motion hmotion
  have hordered : ∀ t ∈ Set.Icc (0 : ℝ) 1, lo t ≤ hi t := by
    intro t ht
    obtain ⟨pmin, pmax, hpmin, hpmax, _, hmaxEq, hminAll, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion t
    have h := hminAll pmax hpmax
    change bodyMinY body motion t ≤ bodyMaxY body motion t
    rw [hmaxEq] at h
    exact h
  have hwidth : ∀ t ∈ Set.Icc (0 : ℝ) 1, hi t - lo t ≤ D := by
    intro t ht
    obtain ⟨pmin, pmax, hpmin, hpmax, hminEq, hmaxEq, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion t
    change bodyMaxY body motion t - bodyMinY body motion t ≤ D
    rw [← hmaxEq, ← hminEq]
    exact hspan t ht pmax hpmax pmin hpmin
  have hentry' : hi 0 ≤ 1 := by
    obtain ⟨_, pmax, _, hpmax, _, hmaxEq, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion 0
    change bodyMaxY body motion 0 ≤ 1
    rw [← hmaxEq]
    exact hentry pmax hpmax
  have hexit' : M + 1 ≤ hi 1 := by
    obtain ⟨_, pmax, _, hpmax, _, hmaxEq, _, _⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion 1
    change M + 1 ≤ bodyMaxY body motion 1
    rw [← hmaxEq]
    exact hexit pmax hpmax
  obtain ⟨a, b, ha0, hab, hb1, hloA, hhiA, hloB, hhiB, hinside⟩ :=
    middle_arm_transition_interval M D hM hD lo hi hlo hhi hordered hwidth
      hentry' hexit'
  have hhiA_lt : hi a < M + 1 := by linarith [hhiA, hD]
  have hloB_gt : 1 < lo b := by linarith [hloB, hD]
  have hbetween : ∀ t, ∀ p ∈ body,
      lo t ≤ (motion (t, p)).2.1 ∧ (motion (t, p)).2.1 ≤ hi t := by
    intro t p hp
    obtain ⟨_, _, _, _, _, _, hminAll, hmaxAll⟩ :=
      bodyY_extrema_attained hbody hne motion hmotion t
    exact ⟨by simpa [lo] using hminAll p hp, by simpa [hi] using hmaxAll p hp⟩
  let bothSlabs : Set ℝ := ⋂ p : X, ⋂ hp : p ∈ body,
    ((fun t => (motion (t, p)).1) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
      ((fun t => (motion (t, p)).2.2) ⁻¹' Set.Icc (0 : ℝ) 1)
  have hbothClosed : IsClosed bothSlabs := by
    dsimp [bothSlabs]
    refine isClosed_iInter fun p => isClosed_iInter fun hp => ?_
    have hpose : Continuous (fun t : ℝ => motion (t, p)) :=
      hmotion.comp (continuous_id.prodMk continuous_const)
    exact (isClosed_Icc.preimage hpose.fst).inter
      (isClosed_Icc.preimage hpose.snd.snd)
  have hinteriorFits : Set.Ioo a b ⊆ bothSlabs := by
    intro t ht
    have htime : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha0 ht.1.le, le_trans ht.2.le hb1⟩
    have ⟨hlo_t, hhi_t⟩ := hinside t ht
    change t ∈ ⋂ p : X, ⋂ hp : p ∈ body,
      ((fun s => (motion (s, p)).1) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
        ((fun s => (motion (s, p)).2.2) ⁻¹' Set.Icc (0 : ℝ) 1)
    simp only [Set.mem_iInter]
    intro p hp
    have ⟨hmin, hmax⟩ := hbetween t p hp
    have hyLower : 1 < (motion (t, p)).2.1 := lt_of_lt_of_le hlo_t hmin
    have hyUpper : (motion (t, p)).2.1 < M + 1 := lt_of_le_of_lt hmax hhi_t
    have hcoords := corridor_middle_slice (hcorridor t htime p hp) hyLower hyUpper
    exact ⟨⟨hcoords.1, hcoords.2.1⟩, ⟨hcoords.2.2.1, hcoords.2.2.2⟩⟩
  have hclosure : closure (Set.Ioo a b) ⊆ bothSlabs := closure_minimal hinteriorFits hbothClosed
  have hclosureEq : closure (Set.Ioo a b) = Set.Icc a b :=
    closure_Ioo (a := a) (b := b) (ne_of_lt hab)
  have hclosedIntervalFits : Set.Icc a b ⊆ bothSlabs := by
    rw [← hclosureEq]
    exact hclosure
  have hrange : ∀ t ∈ Set.Icc a b, 1 ≤ lo t ∧ hi t ≤ M + 1 := by
    intro t ht
    by_cases hta : t = a
    · subst t
      exact ⟨by rw [hloA], by linarith [hhiA, hD]⟩
    · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm hta)
      by_cases htb : t = b
      · subst t
        exact ⟨le_of_lt hloB_gt, le_of_eq hhiB⟩
      · have htb' : t < b := lt_of_le_of_ne ht.2 htb
        have ⟨hlo_t, hhi_t⟩ := hinside t ⟨hat, htb'⟩
        exact ⟨le_of_lt hlo_t, le_of_lt hhi_t⟩
  obtain ⟨p₀, _, hp₀, _, hminEqA, _, _, _⟩ :=
    bodyY_extrema_attained hbody hne motion hmotion a
  obtain ⟨_, p₁, _, hp₁, _, hmaxEqB, _, _⟩ :=
    bodyY_extrema_attained hbody hne motion hmotion b
  have hp₀height : (motion (a, p₀)).2.1 = 1 := by
    calc
      (motion (a, p₀)).2.1 = bodyMinY body motion a := hminEqA
      _ = lo a := rfl
      _ = 1 := hloA
  have hp₁height : (motion (b, p₁)).2.1 = M + 1 := by
    calc
      (motion (b, p₁)).2.1 = bodyMaxY body motion b := hmaxEqB
      _ = hi b := rfl
      _ = M + 1 := hhiB
  refine ⟨a, b, p₀, p₁, ha0, hab, hb1, hp₀, hp₀height, hp₁, hp₁height, ?_⟩
  intro t ht p hp
  have ⟨hlo_t, hhi_t⟩ := hrange t ht
  have ⟨hmin, hmax⟩ := hbetween t p hp
  have hyLower : 1 ≤ (motion (t, p)).2.1 := le_trans hlo_t hmin
  have hyUpper : (motion (t, p)).2.1 ≤ M + 1 := le_trans hmax hhi_t
  have hfits := hclosedIntervalFits ht
  have hfits' : ∀ p ∈ body,
      (motion (t, p)).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (motion (t, p)).2.2 ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [bothSlabs] using hfits
  obtain ⟨hx, hz⟩ := hfits' p hp
  exact ⟨hyLower, hyUpper, hx.1, hx.2, hz.1, hz.2⟩

end OrourkeSofa.RemoteCoreInterval
