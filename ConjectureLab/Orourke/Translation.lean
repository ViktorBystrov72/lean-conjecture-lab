module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace OrourkeSofa.Translation

/-- Membership expressed by the four outer walls and the two reentrant wedges. -/
def Fits (M x y z : ℝ) : Prop :=
  x ≤ 1 ∧ 0 ≤ y ∧ y ≤ M+2 ∧ 0 ≤ z ∧
    (0 ≤ x ∨ y ≤ 1) ∧ (M+1 ≤ y ∨ z ≤ 1)

/-- A point common to the old corridor and its upward translate fits the
corridor whose second elbow has been moved by that translation. -/
theorem shift_intersection (M h x y z : ℝ) (base : Fits M x y z)
    (shifted : Fits M x (y-h) z) : Fits (M+h) x y z := by
  rcases base with ⟨hx, hy, _, hz, hl, _⟩
  rcases shifted with ⟨_, _, hy', _, _, hu⟩
  refine ⟨hx, hy, by linarith, hz, hl, ?_⟩
  exact hu.imp (fun htop => by linarith) id

/-- Six points of the material ball support the six normalized wall
conditions in the narrower corridor. -/
theorem eroded_placement (M e c w x y z : ℝ) (hw : 0 < w) (hwidth : w=1-e-c)
    (hx : Fits M (x+e) y z) (hy₀ : Fits M x (y-e) z) (hy₁ : Fits M x (y+e) z)
    (hz : Fits M x y (z-e)) (hl : Fits M (x-c) (y+c) z)
    (hu : Fits M x (y-c) (z+c)) :
    Fits ((M+2*c)/w) ((x-c)/w) ((y-e)/w) ((z-e)/w) := by
  refine ⟨(div_le_iff₀ hw).2 ?_, div_nonneg hy₀.2.1 hw.le, ?_,
    div_nonneg hz.2.2.2.1 hw.le, ?_, ?_⟩
  · linarith [hx.1]
  · calc
      (y-e)/w ≤ (M+2*c+2*w)/w :=
        (div_le_div_iff_of_pos_right hw).2 (by linarith [hy₁.2.2.1])
      _ = (M+2*c)/w+2 := by rw [add_div, mul_div_cancel_right₀ _ hw.ne']
  · rcases hl.2.2.2.2.1 with h | h
    · exact Or.inl (div_nonneg h hw.le)
    · exact Or.inr ((div_le_iff₀ hw).2 (by linarith))
  · rcases hu.2.2.2.2.2 with h | h
    · left
      calc
        (M+2*c)/w+1 = (M+2*c+w)/w := by rw [add_div (M+2*c) w w, div_self hw.ne']
        _ ≤ (y-e)/w := (div_le_div_iff_of_pos_right hw).2 (by linarith)
    · exact Or.inr ((div_le_iff₀ hw).2 (by linarith))

/-- Place an oriented body against x=1 and z=0. A point may move to the
right and down, within these outer walls, while its y coordinate stays fixed. -/
theorem press (M x x' y z z' : ℝ) (h : Fits M x y z)
    (hx : x ≤ x') (hx' : x' ≤ 1) (hz : z' ≤ z) (hz' : 0 ≤ z') :
    Fits M x' y z' := by
  rcases h with ⟨_,hy,hy',_,ha,hc⟩
  refine ⟨hx',hy,hy',hz',?_,?_⟩
  · exact ha.imp (fun h₀ => le_trans h₀ hx) id
  · exact hc.imp id (fun h₁ => le_trans hz h₁)

/-- The largest world `x` coordinate of a compact material body at time `t`. -/
noncomputable def bodyMaxX {X : Type*} (body : Set X)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sSup ((fun p => (motion (t, p)).1) '' body)

/-- The smallest world `z` coordinate of a compact material body at time `t`. -/
noncomputable def bodyMinZ {X : Type*} (body : Set X)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (t : ℝ) : ℝ :=
  sInf ((fun p => (motion (t, p)).2.2) '' body)

/-- Move each pose right until its rightmost point meets `x = 1`, and down
until its lowest point meets `z = 0`; leave the longitudinal translation fixed. -/
noncomputable def normalizeOuterMotion {X : Type*} (body : Set X)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (tp : ℝ × X) : ℝ × (ℝ × ℝ) :=
  let w := motion tp
  (w.1 + (1 - bodyMaxX body motion tp.1),
    (w.2.1, w.2.2 - bodyMinZ body motion tp.1))

/-- Compactness makes the two outer coordinate extrema continuous in time. -/
theorem continuous_bodyMaxX
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (motion : ℝ × X → ℝ × (ℝ × ℝ))
    (hmotion : Continuous motion) :
    Continuous (fun t => bodyMaxX body motion t) := by
  change Continuous (fun t => sSup ((fun p => (motion (t, p)).1) '' body))
  exact hbody.continuous_sSup (f := fun t p => (motion (t, p)).1)
    hmotion.fst

theorem continuous_bodyMinZ
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (motion : ℝ × X → ℝ × (ℝ × ℝ))
    (hmotion : Continuous motion) :
    Continuous (fun t => bodyMinZ body motion t) := by
  change Continuous (fun t => sInf ((fun p => (motion (t, p)).2.2) '' body))
  exact hbody.continuous_sInf (f := fun t p => (motion (t, p)).2.2)
    hmotion.snd.snd

/-- The outer-wall normalization depends continuously on the original pose
path. -/
theorem continuous_normalizeOuterMotion
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (motion : ℝ × X → ℝ × (ℝ × ℝ))
    (hmotion : Continuous motion) :
    Continuous (normalizeOuterMotion body motion) := by
  have hmax : Continuous (fun tp : ℝ × X => bodyMaxX body motion tp.1) :=
    (continuous_bodyMaxX hbody motion hmotion).comp continuous_fst
  have hmin : Continuous (fun tp : ℝ × X => bodyMinZ body motion tp.1) :=
    (continuous_bodyMinZ hbody motion hmotion).comp continuous_fst
  change Continuous (fun tp : ℝ × X =>
    ((motion tp).1 + (1 - bodyMaxX body motion tp.1),
      ((motion tp).2.1, (motion tp).2.2 - bodyMinZ body motion tp.1)))
  exact (hmotion.fst.add (continuous_const.sub hmax)).prodMk
    ((hmotion.snd.fst).prodMk (hmotion.snd.snd.sub hmin))

/-- If a compact body follows any continuous feasible path, the continuously
normalized path still lies in the corridor at every time. This is the
passage-wide form of `press`; it does not assume contacts in advance. -/
theorem normalizeOuterMotion_fits
    {X : Type*} {body : Set X}
    (hbody : body.Nonempty)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (M : ℝ)
    (hfits : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body,
      Fits M (motion (t, p)).1 (motion (t, p)).2.1 (motion (t, p)).2.2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ body,
      Fits M (normalizeOuterMotion body motion (t, p)).1
        (normalizeOuterMotion body motion (t, p)).2.1
        (normalizeOuterMotion body motion (t, p)).2.2 := by
  intro t ht p hp
  let fx : X → ℝ := fun q => (motion (t, q)).1
  let fz : X → ℝ := fun q => (motion (t, q)).2.2
  have hmaxBound : BddAbove (fx '' body) := by
    refine ⟨1, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact (hfits t ht q hq).1
  have hminBound : BddBelow (fz '' body) := by
    refine ⟨0, ?_⟩
    rintro z ⟨q, hq, rfl⟩
    exact (hfits t ht q hq).2.2.2.1
  have hmaxLe : bodyMaxX body motion t ≤ 1 := by
    apply csSup_le (hbody.image fx)
    rintro y ⟨q, hq, rfl⟩
    exact (hfits t ht q hq).1
  have hminGe : 0 ≤ bodyMinZ body motion t := by
    apply le_csInf (hbody.image fz)
    rintro z ⟨q, hq, rfl⟩
    exact (hfits t ht q hq).2.2.2.1
  have hx : (motion (t, p)).1 ≤ bodyMaxX body motion t :=
    le_csSup hmaxBound (Set.mem_image_of_mem fx hp)
  have hz : bodyMinZ body motion t ≤ (motion (t, p)).2.2 :=
    csInf_le hminBound (Set.mem_image_of_mem fz hp)
  let w := motion (t, p)
  let x' := w.1 + (1 - bodyMaxX body motion t)
  let z' := w.2.2 - bodyMinZ body motion t
  have hpressX := press M w.1 x' w.2.1 w.2.2 w.2.2 (hfits t ht p hp)
    (by dsimp [x']; linarith)
    (by dsimp [x']; linarith)
    le_rfl
    (hfits t ht p hp).2.2.2.1
  have hpressZ := press M x' x' w.2.1 w.2.2 z' hpressX
    le_rfl hpressX.1
    (by dsimp [z']; linarith)
    (by dsimp [z']; linarith)
  change Fits M (w.1 + (1 - bodyMaxX body motion t)) w.2.1
    (w.2.2 - bodyMinZ body motion t)
  exact hpressZ

/-- Compactness attains the two normalized contacts at every fixed time. -/
theorem normalized_outer_contacts
    {X : Type*} [TopologicalSpace X] {body : Set X}
    (hbody : IsCompact body) (hne : body.Nonempty)
    (motion : ℝ × X → ℝ × (ℝ × ℝ)) (hmotion : Continuous motion)
    (t : ℝ) :
    (∃ px ∈ body,
      (normalizeOuterMotion body motion (t, px)).1 = 1) ∧
    (∃ pz ∈ body,
      (normalizeOuterMotion body motion (t, pz)).2.2 = 0) := by
  let fx : X → ℝ := fun p => (motion (t, p)).1
  let fz : X → ℝ := fun p => (motion (t, p)).2.2
  have hfx : Continuous fx :=
    hmotion.fst.comp (continuous_const.prodMk continuous_id)
  have hfz : Continuous fz :=
    hmotion.snd.snd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨px, hpx, hpxMax⟩ := hbody.exists_isMaxOn hne hfx.continuousOn
  obtain ⟨pz, hpz, hpzMin⟩ := hbody.exists_isMinOn hne hfz.continuousOn
  have hgx : IsGreatest (fx '' body) (fx px) := by
    refine ⟨⟨px, hpx, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact hpxMax hq
  have hgz : IsLeast (fz '' body) (fz pz) := by
    refine ⟨⟨pz, hpz, rfl⟩, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact hpzMin hq
  have hpxEq : fx px = bodyMaxX body motion t := by
    simpa [bodyMaxX, fx] using hgx.csSup_eq.symm
  have hpzEq : fz pz = bodyMinZ body motion t := by
    simpa [bodyMinZ, fz] using hgz.csInf_eq.symm
  constructor
  · refine ⟨px, hpx, ?_⟩
    change (motion (t, px)).1 + (1 - bodyMaxX body motion t) = 1
    have h := hpxEq
    change (motion (t, px)).1 = bodyMaxX body motion t at h
    linarith
  · refine ⟨pz, hpz, ?_⟩
    change (motion (t, pz)).2.2 - bodyMinZ body motion t = 0
    have h := hpzEq
    change (motion (t, pz)).2.2 = bodyMinZ body motion t at h
    linarith

/-- h is the highest y coordinate. The span hypothesis applies pointwise
to every material point. The same scalar displacement works for all of them. -/
theorem clip_top (M m x y z h : ℝ) (hm : m ≤ M) (hh : h ≤ M+2)
    (hy : y ≤ h) (span : h-y ≤ m+2) (fits : Fits M x y z) :
    Fits m x (y-max 0 (h-m-2)) z := by
  rcases fits with ⟨hx,hy0,hy1,hz,ha,hc⟩
  rcases le_total (h-m-2) 0 with hneg | hpos
  · rw [max_eq_left hneg, sub_zero]
    refine ⟨hx,hy0,by linarith,hz,ha,?_⟩
    exact hc.imp (fun _ => by linarith) id
  · rw [max_eq_right hpos]
    refine ⟨hx,by linarith,by linarith,hz,?_,?_⟩
    · exact ha.imp id (fun _ => by linarith)
    · exact hc.imp (fun _ => by linarith) id

/-- The one-dimensional translation constraints are compatible exactly when
every lower bound is at most every upper bound. This applies to the global
height bound and to all the lower/upper protrusion tests on a compact body. -/
theorem interval_criterion (low high : Set ℝ) (hL : low.Nonempty)
    (hU : high.Nonempty) :
    (∃ t : ℝ, (∀ a ∈ low, a ≤ t) ∧ (∀ b ∈ high, t ≤ b)) ↔
      ∀ a ∈ low, ∀ b ∈ high, a ≤ b := by
  constructor
  · rintro ⟨t,hlo,hhi⟩ a ha b hb
    exact le_trans (hlo a ha) (hhi b hb)
  · intro h
    rcases hU with ⟨b₀,hb₀⟩
    have hbdd : BddAbove low := ⟨b₀, fun a ha => h a ha b₀ hb₀⟩
    exact ⟨sSup low,fun _ ha => le_csSup hbdd ha,
      fun b hb => csSup_le hL (fun a ha => h a ha b hb)⟩

/-- Strict slack in the four orientation tests yields a common translation
with positive wall margins. The indices mark the four relevant extrema. -/
theorem clearance_placement {ι : Type*} (M η ξ : ℝ) (hmargin : 2*η < ξ)
    (x y z : ι → ℝ) (r s u v : ι)
    (hx : ∀ p, x p ≤ x r) (hz : ∀ p, z s ≤ z p)
    (hymin : ∀ p, y u ≤ y p) (hymax : ∀ p, y p ≤ y v)
    (span : y v-y u ≤ M+2-ξ)
    (lower : ∀ p, x r-x p-1 ≤ -ξ ∨ y p-y u-1 ≤ -ξ)
    (upper : ∀ q, z q-z s-1 ≤ -ξ ∨ y v-y q-1 ≤ -ξ)
    (opposite : ∀ p q, x r-x p-1 ≤ -ξ ∨ z q-z s-1 ≤ -ξ ∨ M+y p-y q ≤ -ξ) :
    ∃ t : ℝ, ∀ p,
      let X := x p+(1-η-x r)
      let Y := y p+t
      let Z := z p+(η-z s)
      X ≤ 1-η ∧ η ≤ Y ∧ Y ≤ M+2-η ∧ η ≤ Z ∧
        (η ≤ X ∨ Y ≤ 1-η) ∧ (M+1+η ≤ Y ∨ Z ≤ 1-η) := by
  let low : Set ℝ := {b | b = η-y u ∨ ∃ q, 1-2*η ≤ z q-z s ∧ b = M+1+η-y q}
  let high : Set ℝ := {b | b = M+2-η-y v ∨ ∃ p, 1-2*η ≤ x r-x p ∧ b = 1-η-y p}
  have hlow : low.Nonempty := ⟨η-y u, Or.inl rfl⟩
  have hhigh : high.Nonempty := ⟨M+2-η-y v, Or.inl rfl⟩
  have compare : ∀ a ∈ low, ∀ b ∈ high, a ≤ b := by
    intro a ha b hb
    rcases ha with ha | ⟨q, hq, ha⟩
    · rcases hb with hb | ⟨p, hp, hb⟩
      · linarith
      · have h := (lower p).resolve_left (by linarith)
        linarith
    · rcases hb with hb | ⟨p, hp, hb⟩
      · have h := (upper q).resolve_left (by linarith)
        linarith
      · have first := (opposite p q).resolve_left (by linarith)
        have h := first.resolve_left (by linarith)
        linarith
  obtain ⟨t, htlow, hthigh⟩ := (interval_criterion low high hlow hhigh).2 compare
  refine ⟨t, fun p => ?_⟩
  dsimp
  have ht0 := htlow _ (Or.inl rfl)
  have ht1 := hthigh _ (Or.inl rfl)
  refine ⟨by linarith [hx p], by linarith [hymin p], by linarith [hymax p],
    by linarith [hz p], ?_, ?_⟩
  · by_cases hp : 1-2*η ≤ x r-x p
    · have h := hthigh (1-η-y p) (Or.inr ⟨p, hp, rfl⟩)
      exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · by_cases hp : 1-2*η ≤ z p-z s
    · have h := htlow (M+1+η-y p) (Or.inr ⟨p, hp, rfl⟩)
      exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- A fixed-orientation Helly theorem. The extremal indices exist for continuous
coordinates on a nonempty compact body. Four may repeat, covering smaller
witness sets. No connectedness of the material set is used. -/
theorem four_point_translation {ι : Type*} (M : ℝ) (x y z : ι → ℝ)
    (r s : ι) (hr : ∀ p, x p ≤ x r) (hs : ∀ p, z s ≤ z p) :
    (∃ a t c : ℝ, ∀ p, Fits M (x p+a) (y p+t) (z p+c)) ↔
    (∀ p q u v : ι, ∃ a t c : ℝ,
      Fits M (x p+a) (y p+t) (z p+c) ∧ Fits M (x q+a) (y q+t) (z q+c) ∧
      Fits M (x u+a) (y u+t) (z u+c) ∧ Fits M (x v+a) (y v+t) (z v+c)) := by
  constructor
  · rintro ⟨a,t,c,h⟩ p q u v
    exact ⟨a,t,c,h p,h q,h u,h v⟩
  · intro h
    let low : Set ℝ := { l | ∃ i, l = -(y i) ∨ (1 < z i-z s ∧ l=M+1-y i) }
    let high : Set ℝ := { u | ∃ i, u = M+2-y i ∨ (1 < x r-x i ∧ u=1-y i) }
    have hl : low.Nonempty := ⟨-(y s),s,Or.inl rfl⟩
    have hu : high.Nonempty := ⟨M+2-y r,r,Or.inl rfl⟩
    have all : ∀ l ∈ low, ∀ u ∈ high, l ≤ u := by
      intro l hlow u hhigh
      obtain ⟨q,hq⟩ := hlow
      obtain ⟨p,hp⟩ := hhigh
      obtain ⟨a,t,c,fp,fq,fr,fs⟩ := h p q r s
      obtain ⟨_,_,hpt,_,hpa,_⟩ := fp
      obtain ⟨_,hqt,_,_,_,hqc⟩ := fq
      have hright := fr.1
      have hbottom := fs.2.2.2.1
      have lo : l ≤ t := by
        rcases hq with hq | ⟨hz,hq⟩
        · linarith
        · rcases hqc with hqc | hqc <;> linarith
      have hi : t ≤ u := by
        rcases hp with hp | ⟨hx,hp⟩
        · linarith
        · rcases hpa with hpa | hpa <;> linarith
      exact le_trans lo hi
    obtain ⟨t,hlo,hhi⟩ := (interval_criterion low high hl hu).2 all
    refine ⟨1-x r,t,-(z s),?_⟩
    intro p
    have hy := hlo (-(y p)) ⟨p,Or.inl rfl⟩
    have hy' := hhi (M+2-y p) ⟨p,Or.inl rfl⟩
    refine ⟨by linarith [hr p],by linarith,by linarith,by linarith [hs p],?_,?_⟩
    · by_cases a : 1 < x r-x p
      · have hi := hhi (1-y p) ⟨p,Or.inr ⟨a,rfl⟩⟩
        exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · by_cases c : 1 < z p-z s
      · have lo := hlo (M+1-y p) ⟨p,Or.inr ⟨c,rfl⟩⟩
        exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

end OrourkeSofa.Translation
