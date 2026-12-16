import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

/-!
# Accumulated vertical projections of the exposed sections

For each abscissa x, fill in the interval between the extreme ordinates
of all points with abscissa at most x. Each exposed point lies near one
of the ends of the earlier interval at x - d. Translating this filled
set by d and comparing the overlap proves the area estimate.
-/

namespace OrourkeSofa.Bands
open Set MeasureTheory
open scoped ENNReal
noncomputable section

abbrev Plane := ℝ × ℝ

def shadow (E : Set Plane) (w : ℝ) : Set Plane :=
  {z | z.1 ≤ w ∧ ∃ p ∈ E, ∃ q ∈ E,
    p.1 ≤ z.1 ∧ q.1 ≤ z.1 ∧ p.2 ≤ z.2 ∧ z.2 ≤ q.2}

def sectionAt (E : Set Plane) (x : ℝ) : Set ℝ := (fun y => (x,y)) ⁻¹' E

def EndCondition (E : Set Plane) (d a b : ℝ) : Prop :=
  ∀ z ∈ E,
    (∀ p ∈ E, p.1 ≤ z.1-d → z.2-p.2 ≤ a) ∨
    (∀ p ∈ E, p.1 ≤ z.1-d → p.2-z.2 ≤ b)

theorem shadow_compact {E : Set Plane} {w h r : ℝ}
    (hk : IsCompact E) (box : E ⊆ Icc 0 w ×ˢ Icc 0 h) :
    IsCompact (shadow E r) := by
  let C := Icc 0 r ×ˢ Icc 0 h
  let S := {u : Plane × Plane × Plane | u.2.1.1 ≤ u.1.1 ∧
    u.2.2.1 ≤ u.1.1 ∧ u.2.1.2 ≤ u.1.2 ∧ u.1.2 ≤ u.2.2.2}
  have cs : IsClosed S := by
    unfold S
    simp only [ofPred_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))))
  have eq : shadow E r = Prod.fst '' ((C ×ˢ E ×ˢ E) ∩ S) := by
    ext z
    constructor
    · rintro ⟨hr,p,hp,q,hq,hx,hx',hy,hy'⟩
      exact ⟨(z,p,q),⟨⟨⟨⟨(box hp).1.1.trans hx,hr⟩,(box hp).2.1.trans hy,
        hy'.trans (box hq).2.2⟩,hp,hq⟩,hx,hx',hy,hy'⟩,rfl⟩
    · rintro ⟨⟨z,p,q⟩,⟨⟨hz,hp,hq⟩,hs⟩,rfl⟩
      exact ⟨hz.1.2,p,hp,q,hq,hs⟩
  rw [eq]
  exact (((isCompact_Icc.prod isCompact_Icc).prod
    (hk.prod hk)).inter_right cs).image continuous_fst

/-- Each end piece has its own diameter bound. There is no need to
choose measurable directions or a measurable partition of the points. -/
theorem end_pieces {A D : Set ℝ} {a b : ℝ}
    (ends : ∀ y ∈ A, (∀ z ∈ D, y-z ≤ a) ∨ (∀ z ∈ D, z-y ≤ b)) :
    volume (A ∩ D) ≤ ENNReal.ofReal a + ENNReal.ofReal b := by
  let L := {y ∈ D | ∀ z ∈ D, y-z ≤ a}
  let R := {y ∈ D | ∀ z ∈ D, z-y ≤ b}
  have cover : A ∩ D ⊆ L ∪ R := by
    rintro y ⟨hy,hd⟩
    exact (ends y hy).imp (fun l => ⟨hd,l⟩) (fun r => ⟨hd,r⟩)
  have diam (B : Set ℝ) (c : ℝ) (d : ∀ u ∈ B, ∀ v ∈ B, u-v ≤ c) :
      volume B ≤ ENNReal.ofReal c := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
    intro u hu v hv
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith [d v hv u hu], d u hu v hv⟩)
  exact (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add
    (diam L a (fun _ hx _ hy => hx.2 _ hy.1))
    (diam R b (fun _ hx _ hy => hy.2 _ hx.1))))

theorem shadow_step {E : Set Plane} {w h d a b : ℝ}
    (box : E ⊆ Icc 0 w ×ˢ Icc 0 h) (hd : 0 ≤ d)
    (ends : EndCondition E d a b) (x : ℝ) :
    sectionAt E x ∪ sectionAt (shadow E w) (x-d) ⊆ sectionAt (shadow E (w+d)) x ∧
    volume (sectionAt E x ∩ sectionAt (shadow E w) (x-d)) ≤
      (Icc d w).indicator (fun _ => ENNReal.ofReal a + ENNReal.ofReal b) x := by
  constructor
  · rintro y (hy|⟨hw,p,hp,q,hq,hx,hx',ht,hb⟩)
    · have hh : x ≤ w := (box hy).1.2
      exact ⟨by dsimp; linarith,_,hy,_,hy,le_rfl,le_rfl,le_rfl,le_rfl⟩
    · dsimp at hw hx hx'
      exact ⟨by dsimp; linarith,p,hp,q,hq,by dsimp; linarith,by dsimp; linarith,ht,hb⟩
  · by_cases hh : x ∈ Icc d w
    · rw [indicator_of_mem hh]
      apply end_pieces
      intro y hy
      rcases ends (x,y) hy with hl|hr
      · left
        rintro z ⟨_,p,hp,_,_,hx,_,hz,_⟩
        change p.2 ≤ z at hz
        have h : y-p.2 ≤ a := hl p hp hx
        linarith
      · right
        rintro z ⟨_,_,_,q,hq,_,hx,_,hz⟩
        change z ≤ q.2 at hz
        have h : q.2-y ≤ b := hr q hq hx
        linarith
    · rw [indicator_of_notMem hh]
      have e : sectionAt E x ∩ sectionAt (shadow E w) (x-d) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro y ⟨hy,_,p,hp,_,_,hx,_⟩
        change p.1 ≤ x-d at hx
        exact hh ⟨by linarith [(box hp).1.1],(box hy).1.2⟩
      rw [e,measure_empty]

/-- An exposed compact set in a w by h rectangle. Only points at
horizontal distance at least d need to be compared. -/
theorem area_bound {E : Set Plane} {w h d a b : ℝ}
    (hk : IsCompact E) (box : E ⊆ Icc 0 w ×ˢ Icc 0 h)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ends : EndCondition E d a b) :
    volume E ≤ ENNReal.ofReal (d*h + max 0 (w-d)*(a+b)) := by
  have ks : IsCompact (shadow E w) := shadow_compact hk box
  have kt : IsCompact (shadow E (w+d)) := shadow_compact hk box
  have fm {A : Set Plane} (hA : MeasurableSet A) :
      Measurable fun x => volume (sectionAt A x) := measurable_measure_prodMk_left hA
  have fi {A : Set Plane} (hA : MeasurableSet A) :
      ∫⁻ x, volume (sectionAt A x) = volume A := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hA]
    rfl
  have shift : ∫⁻ x, volume (sectionAt (shadow E w) (x-d)) = volume (shadow E w) := by
    simp_rw [sub_eq_add_neg]
    exact ((measurePreserving_add_right (volume : Measure ℝ) (-d)).lintegral_comp
      (fm ks.measurableSet)).trans (fi ks.measurableSet)
  have step (x : ℝ) :
      volume (sectionAt E x) + volume (sectionAt (shadow E w) (x-d)) ≤
        volume (sectionAt (shadow E (w+d)) x) +
          (Icc d w).indicator (fun _ => ENNReal.ofReal a + ENNReal.ofReal b) x := by
    have u := shadow_step box hd ends x
    have m : MeasurableSet (sectionAt E x) :=
      hk.measurableSet.preimage (measurable_const.prodMk measurable_id)
    rw [← measure_union_add_inter' m _]
    exact add_le_add (measure_mono u.1) u.2
  have cut : shadow E (w+d) ⊆ shadow E w ∪ (Icc w (w+d) ×ˢ Icc 0 h) := by
    rintro z ⟨hw,p,hp,q,hq,hx,hx',hy,hy'⟩
    rcases le_total z.1 w with l|r
    · exact Or.inl ⟨l,p,hp,q,hq,hx,hx',hy,hy'⟩
    · exact Or.inr ⟨⟨r,hw⟩,(box hp).2.1.trans hy,hy'.trans (box hq).2.2⟩
  have more := (measure_mono (μ := volume) cut).trans (measure_union_le _ _)
  rw [Measure.volume_eq_prod, Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    add_sub_cancel_left,sub_zero,← ENNReal.ofReal_mul hd] at more
  have bound := lintegral_mono (μ := volume) step
  rw [lintegral_add_left (fm hk.measurableSet),fi hk.measurableSet,shift,
    lintegral_add_left (fm kt.measurableSet),fi kt.measurableSet,
    lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_add ha hb,← ENNReal.ofReal_mul (add_nonneg ha hb)] at bound
  have le := bound.trans (add_le_add_left more _)
  rw [add_assoc,add_comm (volume E)] at le
  have finite : volume (shadow E w) ≠ ∞ := ks.measure_lt_top.ne
  apply (ENNReal.add_le_add_iff_left finite).mp
  refine le.trans (add_le_add_right ?_ _)
  rw [ENNReal.ofReal_add (mul_nonneg hd hh)
    (mul_nonneg (le_max_left 0 _) (add_nonneg ha hb))]
  apply add_le_add_right
  rw [mul_comm (max 0 _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_max_right 0 _) (add_nonneg ha hb))

/-- The cosine c can be negative. Its contribution past the first d
units is then charged only on the remaining width of the rectangle. -/
theorem end_margin {w d c x : ℝ} (hd : d ≤ x) (hw : x ≤ w) :
    d-c*x ≤ d*(1-c)+max 0 (-c)*max 0 (w-d) := by
  have u := mul_le_mul (le_max_right 0 (-c))
    (show x-d ≤ max 0 (w-d) from (sub_le_sub_right hw _).trans (le_max_right _ _))
    (sub_nonneg.mpr hd) (le_max_left _ _)
  linarith

/-- A different unit normal is permitted at each point. Only its
two scalar margin bounds and the strict comparison are used here. -/
theorem exposed_area {E : Set Plane} {w h d a b : ℝ}
    (he : MeasurableSet E) (box : E ⊆ Icc 0 w ×ˢ Icc 0 h)
    (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (exposed : ∀ z ∈ E, ∃ c s : ℝ,
      (∀ p ∈ E, c*(z.1-p.1)+s*(z.2-p.2) < d) ∧
      (0 ≤ s → d*(1-c)+max 0 (-c)*max 0 (w-d) ≤ s*a) ∧
      (s < 0 → d*(1-c)+max 0 (-c)*max 0 (w-d) ≤ -s*b)) :
    volume E ≤ ENNReal.ofReal (d*h + max 0 (w-d)*(a+b)) := by
  rw [he.measure_eq_iSup_isCompact volume]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun hk => ?_
  apply area_bound hk (sub.trans box) hd hh ha hb
  intro z hz
  obtain ⟨c,s,cmp,lo,hi⟩ := exposed z (sub hz)
  have aux (p : Plane) (hp : p ∈ K) (hx : p.1 ≤ z.1-d) :
      s*(z.2-p.2) < d*(1-c)+max 0 (-c)*max 0 (w-d) := by
    refine lt_of_lt_of_le ?_ (end_margin (c := c) (x := z.1-p.1)
      (by linarith) (by linarith [(box (sub hz)).1.2,(box (sub hp)).1.1]))
    linarith [cmp p (sub hp)]
  rcases le_or_gt 0 s with h|h
  · left
    intro p hp hx
    by_contra! bad
    exact (aux p hp hx).not_ge ((lo h).trans (mul_le_mul_of_nonneg_left bad.le h))
  · right
    intro p hp hx
    by_contra! bad
    have v := mul_le_mul_of_nonneg_left bad.le (neg_nonneg.mpr h.le)
    linarith [aux p hp hx,hi h]

#print axioms shadow_compact
#print axioms end_pieces
#print axioms shadow_step
#print axioms area_bound
#print axioms end_margin
#print axioms exposed_area

end
end OrourkeSofa.Bands
