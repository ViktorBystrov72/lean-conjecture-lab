module

public import ConjectureLab.Orourke.Translation
public import ConjectureLab.Orourke.RemoteCoreInterval
public import ConjectureLab.Orourke.RemoteSupportWidth

/-!
# Simultaneous contact normalization of a remote passage

The time-dependent height parameter uses the original lowest point. It need
not be monotone. The formula leaves the rotation unchanged and works even
when the path crosses between the elbows infinitely often.
-/

@[expose] public section

namespace OrourkeSofa.RemoteNormalization

open OrourkeSofa.Translation OrourkeSofa.RemoteCoreInterval
open O'Rourke.RemoteTurns.SupportWidth

abbrev Point := ℝ × (ℝ × ℝ)

noncomputable def phase (M D lo : ℝ) : ℝ :=
  max 0 (min 1 ((lo - 1) / (M - D)))

lemma phase_bounds (M D lo : ℝ) : 0 ≤ phase M D lo ∧ phase M D lo ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma phase_entry {M D lo : ℝ} (hD : D < M) (hlo : lo ≤ 1) :
    phase M D lo = 0 := by
  exact max_eq_left (le_trans (min_le_right _ _)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (sub_nonneg.mpr hD.le)))

lemma phase_exit {M D lo hi : ℝ} (hD : D < M) (hspan : hi - lo ≤ D)
    (hhi : M + 1 ≤ hi) : phase M D lo = 1 := by
  have h : 1 ≤ (lo - 1) / (M - D) :=
    (le_div_iff₀ (sub_pos.mpr hD)).mpr (by linarith)
  rw [phase, min_eq_left h, max_eq_right zero_le_one]

noncomputable def height (M D lo hi y : ℝ) : ℝ :=
  y - lo + phase M D lo * (M + 2 - (hi - lo))

/-- Moving an entire pose to the chosen height preserves both reentrant
clauses. A point outside the middle square forces the correct phase. -/
theorem height_fits {M D lo hi x y z : ℝ} (hD : D < M) (hspan : hi - lo ≤ D)
    (hfloor : 0 ≤ lo) (hceiling : hi ≤ M + 2)
    (hl : lo ≤ y) (hu : y ≤ hi) (h : Fits M x y z) :
    Fits M x (height M D lo hi y) z := by
  obtain ⟨hx, hy, hy', hz, hA, hC⟩ := h
  obtain ⟨hp, hp'⟩ := phase_bounds M D lo
  have room : 0 ≤ M + 2 - (hi - lo) := by linarith
  unfold height
  refine ⟨hx, add_nonneg (sub_nonneg.mpr hl) (mul_nonneg hp room), ?_, hz, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hp' room]
  · rcases hA with hA | hA
    · exact Or.inl hA
    · right
      rw [phase_entry hD (hl.trans hA), zero_mul]
      linarith
  · rcases hC with hC | hC
    · left
      rw [phase_exit hD hspan (hC.trans hu), one_mul]
      linarith
    · exact Or.inr hC

variable {X : Type*} {body : Set X} {f : ℝ × X → Point} {M D : ℝ}

/-- First press against the two transverse outer walls. Then adjust only y. -/
noncomputable def place (body : Set X) (f : ℝ × X → Point)
    (M D : ℝ) (tp : ℝ × X) : Point :=
  let w := normalizeOuterMotion body f tp
  (w.1, height M D (bodyMinY body f tp.1) (bodyMaxY body f tp.1) w.2.1, w.2.2)

/-- The same displacement is applied to every material point at time t. -/
theorem place_displacement (body : Set X) (f : ℝ × X → Point)
    (M D t : ℝ) (p q : X) :
    place body f M D (t,p) - place body f M D (t,q) = f (t,p) - f (t,q) := by
  ext <;> simp [place, height, normalizeOuterMotion]

variable [TopologicalSpace X]

theorem continuous_place (hc : IsCompact body) (hf : Continuous f) (M D : ℝ) :
    Continuous (place body f M D) := by
  have ho := continuous_normalizeOuterMotion hc f hf
  have hl : Continuous (fun tp : ℝ × X => bodyMinY body f tp.1) :=
    (continuous_bodyMinY hc f hf).comp continuous_fst
  have hu : Continuous (fun tp : ℝ × X => bodyMaxY body f tp.1) :=
    (continuous_bodyMaxY hc f hf).comp continuous_fst
  have hp : Continuous (fun tp : ℝ × X => phase M D (bodyMinY body f tp.1)) :=
    continuous_const.max (continuous_const.min ((hl.sub continuous_const).div_const _))
  exact ho.fst.prodMk (((ho.snd.fst.sub hl).add
    (hp.mul (continuous_const.sub (hu.sub hl)))).prodMk ho.snd.snd)

/-- The longitudinal span condition follows from any diameter bound D < M
for a rigid passage. No assumptions on visits or contact selections occur. -/
theorem place_fits_contacts (hc : IsCompact body) (hne : body.Nonempty)
    (hf : Continuous f) (hD : D < M)
    (hspan : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body, ∀ q ∈ body,
      (f (t,p)).2.1 - (f (t,q)).2.1 ≤ D)
    (hfits : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body,
      Fits M (f (t,p)).1 (f (t,p)).2.1 (f (t,p)).2.2)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ p ∈ body, Fits M (place body f M D (t,p)).1
      (place body f M D (t,p)).2.1 (place body f M D (t,p)).2.2) ∧
    (∃ p ∈ body, (place body f M D (t,p)).1 = 1) ∧
    (∃ p ∈ body, (place body f M D (t,p)).2.2 = 0) ∧
    (bodyMinY body f t ≤ 1 → ∃ p ∈ body, (place body f M D (t,p)).2.1 = 0) ∧
    (M + 1 ≤ bodyMaxY body f t → ∃ p ∈ body, (place body f M D (t,p)).2.1 = M + 2) := by
  obtain ⟨a,b,ha,hb,heqa,heqb,hlo,hhi⟩ := bodyY_extrema_attained hc hne f hf t
  have hw : bodyMaxY body f t - bodyMinY body f t ≤ D := by
    rw [← heqa, ← heqb]
    exact hspan t ht b hb a ha
  have hfloor : 0 ≤ bodyMinY body f t := heqa ▸ (hfits t ht a ha).2.1
  have hceiling : bodyMaxY body f t ≤ M + 2 := heqb ▸ (hfits t ht b hb).2.2.1
  obtain ⟨hx,hz⟩ := normalized_outer_contacts hc hne f hf t
  refine ⟨?_, hx, hz, ?_, ?_⟩
  · intro p hp
    exact height_fits hD hw hfloor hceiling (hlo p hp) (hhi p hp)
      (normalizeOuterMotion_fits hne f M hfits t ht p hp)
  · intro h
    refine ⟨a,ha,?_⟩
    change height M D (bodyMinY body f t) (bodyMaxY body f t) (f (t,a)).2.1 = 0
    rw [height, heqa, phase_entry hD h, zero_mul, sub_self, add_zero]
  · intro h
    refine ⟨b,hb,?_⟩
    change height M D (bodyMinY body f t) (bodyMaxY body f t) (f (t,b)).2.1 = M + 2
    rw [height, heqb, phase_exit hD hw h, one_mul]
    ring

/-- Attained upper and lower wall scores can refer to different times,
different slopes and different points. Both gaps vanish nonetheless. -/
theorem mixed_contact_gaps_zero (B : Set MaterialPoint)
    (q r : Slope) (c d : ℝ)
    (hUpper : ∀ p ∈ B, score q p ≤ c) (hLower : ∀ p ∈ B, d ≤ score r p)
    (hc : ∃ p ∈ B, score q p = c) (hd : ∃ p ∈ B, score r p = d) :
    upperContactGap B q c = 0 ∧ lowerContactGap B r d = 0 := by
  have hmax : IsGreatest (score q '' B) c := by
    refine ⟨hc, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hUpper p hp
  have hmin : IsLeast (score r '' B) d := by
    refine ⟨hd, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hLower p hp
  simp [upperContactGap, lowerContactGap, upperSupport, lowerSupport,
    hmax.csSup_eq, hmin.csInf_eq]

end OrourkeSofa.RemoteNormalization
