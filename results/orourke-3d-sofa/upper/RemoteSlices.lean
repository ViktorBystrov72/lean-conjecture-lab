import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

/-!
# Truncating the chords of a half-difference polygon

In orthonormal coordinates with the first axis along the section comparison,
let P be a compact convex enclosure of the half-differences of the
measurable set E. If every horizontal slice of E has
diameter at most L, then |E| + |(P - L/2) ∩ (P + L/2)| ≤ |P|, with both
translations horizontal. No convexity of E or connectedness of its slices
is needed.
-/

namespace OrourkeSofa.Slices

open Set MeasureTheory
open scoped ENNReal

noncomputable section

abbrev Plane := ℝ × ℝ

def fiber (A : Set Plane) (y : ℝ) : Set ℝ := (fun x => (x, y)) ⁻¹' A

def overlap (P : Set Plane) (L : ℝ) : Set Plane :=
  {p | (p.1 - L/2, p.2) ∈ P ∧ (p.1 + L/2, p.2) ∈ P}

theorem overlap_measurable {P : Set Plane} (pk : IsCompact P) (L : ℝ) :
    MeasurableSet (overlap P L) := by
  have h₁ : Continuous fun p : Plane => (p.1 - L/2, p.2) := by fun_prop
  have h₂ : Continuous fun p : Plane => (p.1 + L/2, p.2) := by fun_prop
  exact (pk.measurableSet.preimage h₁.measurable).inter
    (pk.measurableSet.preimage h₂.measurable)

theorem fiber_interval {H : Set Plane} (hk : IsCompact H) (hc : Convex ℝ H) (y : ℝ) :
    ∃ a b, fiber H y = Icc a b := by
  by_cases hn : (fiber H y).Nonempty
  · have compact : IsCompact (fiber H y) := by
      have eq : fiber H y = Prod.fst '' (H ∩ {p : Plane | p.2 = y}) := by
        ext x
        constructor
        · intro hx
          exact ⟨(x, y), ⟨hx, rfl⟩, rfl⟩
        · rintro ⟨⟨s, t⟩, ⟨h, rfl⟩, rfl⟩
          exact h
      rw [eq]
      exact (hk.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
    have convex : Convex ℝ (fiber H y) := by
      intro x hx z hz a b ha hb hab
      have h := hc (show (x,y) ∈ H from hx) (show (z,y) ∈ H from hz) ha hb hab
      change (a*x+b*z, a*y+b*y) ∈ H at h
      rw [← add_mul, hab, one_mul] at h
      exact h
    exact ⟨_, _, eq_Icc_of_connected_compact ⟨hn, convex.isPreconnected⟩ compact⟩
  · exact ⟨1, 0, (not_nonempty_iff_eq_empty.mp hn).trans
      (Icc_eq_empty_of_lt (by norm_num : (0:ℝ) < 1)).symm⟩

theorem overlap_fiber {P : Set Plane} {L y l r : ℝ} (hL : 0 ≤ L)
    (hp : fiber P y = Icc l r) :
    fiber (overlap P L) y = Icc (l+L/2) (r-L/2) := by
  ext x
  change (x-L/2 ∈ fiber P y ∧ x+L/2 ∈ fiber P y) ↔ _
  rw [hp, mem_Icc, mem_Icc, mem_Icc]
  constructor
  · rintro ⟨⟨h, _⟩, ⟨_, k⟩⟩
    constructor <;> linarith
  · rintro ⟨h, k⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Combine the two caps before integration, including empty slices of P. -/
theorem truncate {s : ℝ≥0∞} {L l r : ℝ} (hL : 0 ≤ L)
    (hs : s ≤ ENNReal.ofReal L + ENNReal.ofReal L)
    (hp : s ≤ volume (Icc l r) + volume (Icc l r)) :
    s + (volume (Icc (l+L/2) (r-L/2)) + volume (Icc (l+L/2) (r-L/2))) ≤
      volume (Icc l r) + volume (Icc l r) := by
  by_cases h : r-l ≤ L
  · have he : volume (Icc (l+L/2) (r-L/2)) = 0 := by
      rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]
      linarith
    simpa only [he, add_zero] using hp
  · have hi : ENNReal.ofReal L + volume (Icc (l+L/2) (r-L/2)) =
        volume (Icc l r) := by
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add hL (by linarith)]
      congr 1
      linarith
    refine (add_le_add_left hs _).trans ?_
    rw [add_add_add_comm, hi]

theorem pair_bound {E H P : Set Plane} {y l r : ℝ}
    (he : E ⊆ H) (hk : IsCompact H) (hc : Convex ℝ H)
    (symm : (fiber H y).Nonempty ↔ (fiber H (-y)).Nonempty)
    (diff : ∀ x ∈ fiber H y, ∀ z ∈ fiber H (-y), (x-z)/2 ∈ fiber P y)
    (hp : fiber P y = Icc l r) :
    volume (fiber E y) + volume (fiber E (-y)) ≤ volume (Icc l r) + volume (Icc l r) := by
  refine (add_le_add (measure_mono (preimage_mono (f := fun x : ℝ => (x,y)) he))
    (measure_mono (preimage_mono (f := fun x : ℝ => (x,-y)) he))).trans ?_
  change volume (fiber H y) + volume (fiber H (-y)) ≤ _
  by_cases hy : (fiber H y).Nonempty
  · obtain ⟨a,b,hab⟩ := fiber_interval hk hc y
    obtain ⟨c,d,hcd⟩ := fiber_interval hk hc (-y)
    have hneg := symm.mp hy
    rw [hab, nonempty_Icc] at hy
    rw [hcd, nonempty_Icc] at hneg
    rw [hab, hcd, hp] at diff
    have low := (diff a (left_mem_Icc.mpr hy) d (right_mem_Icc.mpr hneg)).1
    have high := (diff b (right_mem_Icc.mpr hy) c (left_mem_Icc.mpr hneg)).2
    rw [hab, hcd, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hy) (sub_nonneg.mpr hneg),
      ← ENNReal.ofReal_add (by linarith : 0 ≤ r-l) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · have hn := mt symm.mpr hy
    rw [not_nonempty_iff_eq_empty.mp hy, not_nonempty_iff_eq_empty.mp hn]
    simp

theorem centered_area_bound {E H P : Set Plane} {L : ℝ} (hL : 0 ≤ L)
    (meas : MeasurableSet E) (he : E ⊆ H) (hk : IsCompact H) (hc : Convex ℝ H)
    (pk : IsCompact P) (pc : Convex ℝ P)
    (symm : ∀ y, (fiber H y).Nonempty ↔ (fiber H (-y)).Nonempty)
    (diff : ∀ v ∈ H, ∀ w ∈ H, ((v.1-w.1)/2, (v.2-w.2)/2) ∈ P)
    (span : ∀ y, ∀ x ∈ fiber E y, ∀ z ∈ fiber E y, z ≤ x → x-z ≤ L) :
    volume E + volume (overlap P L) ≤ volume P := by
  have hcut := overlap_measurable pk L
  have cutvol (y : ℝ) : volume (fiber E y) ≤ ENNReal.ofReal L := by
    refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
    intro x hx z hz
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total z x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact span y x hx z hz h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact span y z hz x hx h
  have slice (y : ℝ) :
      volume (fiber E y) + volume (fiber E (-y)) +
          (volume (fiber (overlap P L) y) + volume (fiber (overlap P L) y)) ≤
        volume (fiber P y) + volume (fiber P y) := by
    obtain ⟨l,r,hr⟩ := fiber_interval pk pc y
    rw [overlap_fiber hL hr, hr]
    refine truncate hL (add_le_add (cutvol y) (cutvol (-y)))
      (pair_bound he hk hc (symm y) ?_ hr)
    intro x hx z hz
    have h := diff (x,y) hx (z,-y) hz
    change ((x-z)/2, (y - -y)/2) ∈ P at h
    rwa [show (y - -y)/2 = y by ring] at h
  have fm {A : Set Plane} (h : MeasurableSet A) :
      Measurable fun y => volume (fiber A y) := measurable_measure_prodMk_right h
  have fi {A : Set Plane} (h : MeasurableSet A) :
      ∫⁻ y, volume (fiber A y) = volume A := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm h]
    rfl
  have reflect : MeasurePreserving (fun y : ℝ => -y) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
  have neg : ∫⁻ y, volume (fiber E (-y)) = volume E :=
    (reflect.lintegral_comp (fm meas)).trans (fi meas)
  have fsum : Measurable (fun y : ℝ =>
      volume (fiber E y) + volume (fiber E (-y))) :=
    (fm meas).add ((fm meas).comp measurable_neg)
  have bound := lintegral_mono (μ := volume) slice
  rw [lintegral_add_left fsum,
    lintegral_add_left (fm meas), lintegral_add_left (fm hcut),
    lintegral_add_left (fm pk.measurableSet), fi meas, neg, fi hcut, fi pk.measurableSet,
    add_add_add_comm] at bound
  by_contra! h
  exact (ENNReal.add_lt_add h h).not_ge bound

/-- The enclosure survives taking the closed convex hull in both arguments. -/
theorem hull_differences {E P : Set Plane} (pk : IsCompact P) (pc : Convex ℝ P)
    (diff : ∀ v ∈ E, ∀ w ∈ E, ((v.1-w.1)/2, (v.2-w.2)/2) ∈ P) :
    ∀ v ∈ closedConvexHull ℝ E, ∀ w ∈ closedConvexHull ℝ E,
      ((v.1-w.1)/2, (v.2-w.2)/2) ∈ P := by
  intro v hv w hw
  have first (z : Plane) (hz : z ∈ E) : ((v.1-z.1)/2, (v.2-z.2)/2) ∈ P := by
    let f := fun u : Plane => ((u.1-z.1)/2, (u.2-z.2)/2)
    suffices closedConvexHull ℝ E ⊆ f ⁻¹' P from this hv
    refine closedConvexHull_min (fun u hu => diff u hu z hz) ?_
      (pk.isClosed.preimage (show Continuous f by unfold f; fun_prop))
    intro u hu t ht a b ha hb hab
    have eq : f (a • u + b • t) = a • f u + b • f t := by
      ext <;> simp [f] <;> nlinarith [congrArg (· * z.1) hab, congrArg (· * z.2) hab]
    rw [mem_preimage, eq]
    exact pc hu ht ha hb hab
  let g := fun u : Plane => ((v.1-u.1)/2, (v.2-u.2)/2)
  suffices closedConvexHull ℝ E ⊆ g ⁻¹' P from this hw
  refine closedConvexHull_min (fun u hu => first u hu) ?_
    (pk.isClosed.preimage (show Continuous g by unfold g; fun_prop))
  intro u hu t ht a b ha hb hab
  have eq : g (a • u + b • t) = a • g u + b • g t := by
    ext <;> simp [g] <;> nlinarith [congrArg (· * v.1) hab, congrArg (· * v.2) hab]
  rw [mem_preimage, eq]
  exact pc hu ht ha hb hab

/-- No center or convex enclosure of E is required in the hypotheses. -/
theorem area_bound {E P : Set Plane} {L : ℝ} (hL : 0 ≤ L)
    (meas : MeasurableSet E) (pk : IsCompact P) (pc : Convex ℝ P)
    (diff : ∀ v ∈ E, ∀ w ∈ E, ((v.1-w.1)/2, (v.2-w.2)/2) ∈ P)
    (span : ∀ y, ∀ x ∈ fiber E y, ∀ z ∈ fiber E y, z ≤ x → x-z ≤ L) :
    volume E + volume (overlap P L) ≤ volume P := by
  rcases E.eq_empty_or_nonempty with h|⟨w, hw⟩
  · subst E
    exact centered_area_bound hL meas (Subset.rfl) isCompact_empty convex_empty
      pk pc (by intro y; simp [fiber]) diff span
  let H := closedConvexHull ℝ E
  have hd := hull_differences pk pc diff
  have he : E ⊆ H := subset_closedConvexHull
  have hc : Convex ℝ H := convex_closedConvexHull
  have hk : IsCompact H := by
    let f := fun v : Plane => (2*v.1+w.1, 2*v.2+w.2)
    refine (pk.image (show Continuous f by unfold f; fun_prop)).of_isClosed_subset
      isClosed_closedConvexHull ?_
    intro v hv
    refine ⟨_, hd v hv w (he hw), ?_⟩
    ext <;> simp [f] <;> ring
  have conn : IsConnected H := ⟨⟨w, he hw⟩, hc.isPreconnected⟩
  obtain ⟨a,b,proj⟩ : ∃ a b, Prod.snd '' H = Icc a b :=
    ⟨_, _, eq_Icc_of_connected_compact (conn.image _ continuous_snd.continuousOn)
      (hk.image continuous_snd)⟩
  let d := (a+b)/2
  let f := fun v : Plane => v + (0,d)
  have cont : Continuous f := by unfold f; fun_prop
  have ms : MeasurableSet (f ⁻¹' E) := meas.preimage cont.measurable
  have vol : volume (f ⁻¹' E) = volume E := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm ms, Measure.prod_apply_symm meas]
    have shift := (measurePreserving_add_right (volume : Measure ℝ) d).lintegral_comp
      (measurable_measure_prodMk_right (μ := volume) meas)
    simpa [f, Function.comp_def, preimage] using shift
  rw [← vol]
  have hfk : IsCompact (f ⁻¹' H) := (Homeomorph.addRight (0,d)).isCompact_preimage.mpr hk
  refine centered_area_bound hL ms (preimage_mono he) hfk ?_ pk pc ?_ ?_ ?_
  · intro v hv u hu s t hs ht hst
    have eq : f (s • v + t • u) = s • f v + t • f u := by
      ext <;> simp [f]
      nlinarith [congrArg (· * d) hst]
    rw [mem_preimage, eq]
    exact hc hv hu hs ht hst
  · have pr (y : ℝ) : (fiber (f ⁻¹' H) y).Nonempty ↔ y+d ∈ Icc a b := by
      rw [← proj]
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨f (x,y),hx,rfl⟩
      · rintro ⟨⟨x,z⟩,hx,hz⟩
        change z = y+d at hz
        subst z
        exact ⟨x, by simpa [fiber, f] using hx⟩
    intro y
    rw [pr, pr, mem_Icc, mem_Icc]
    unfold d
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  · intro v hv u hu
    simpa [f] using hd (f v) hv (f u) hu
  · intro y x hx z hz
    exact span (y+d) x (by simpa [fiber,f] using hx) z (by simpa [fiber,f] using hz)

/-- Compress each horizontal interval to a centered interval of length at
most L. Retaining a witness x for its center before compression makes the
Minkowski inclusion transparent. -/
def compressed (P : Set Plane) (L : ℝ) : Set Plane :=
  {u | |2*u.1| ≤ L ∧ ∃ x : ℝ, (x-u.1,u.2) ∈ P ∧ (x+u.1,u.2) ∈ P}

theorem compressed_mono {P Q : Set Plane} {L M : ℝ} (hp : P ⊆ Q) (hl : L ≤ M) :
    compressed P L ⊆ compressed Q M := by
  rintro _ ⟨h, x, hx, hx'⟩
  exact ⟨h.trans hl, x, hp hx, hp hx'⟩

theorem compressed_compact {P : Set Plane} (pk : IsCompact P) (L : ℝ) :
    IsCompact (compressed P L) := by
  let f := fun p : Plane × Plane => ((p.2.1-p.1.1)/2, p.1.2)
  let A := {p : Plane × Plane | p.1.2 = p.2.2 ∧ |p.2.1-p.1.1| ≤ L}
  have closed : IsClosed A := by
    exact (isClosed_eq (by fun_prop : Continuous (fun p : Plane × Plane => p.1.2))
      (by fun_prop : Continuous (fun p : Plane × Plane => p.2.2))).inter
      (isClosed_le (by fun_prop : Continuous (fun p : Plane × Plane => |p.2.1-p.1.1|))
        continuous_const)
  have eq : compressed P L = f '' ((P ×ˢ P) ∩ A) := by
    ext u
    constructor
    · rintro ⟨h, x, hx, hx'⟩
      refine ⟨((x-u.1,u.2),(x+u.1,u.2)), ⟨⟨hx,hx'⟩, rfl, ?_⟩, ?_⟩
      · change |x+u.1-(x-u.1)| ≤ L
        rwa [show x+u.1-(x-u.1) = 2*u.1 by ring]
      · ext <;> simp [f]
    · rintro ⟨⟨⟨x,y⟩,⟨z,t⟩⟩, ⟨⟨hx,hz⟩, h, hl⟩, rfl⟩
      change y=t at h
      subst t
      change |z-x| ≤ L at hl
      simp only [compressed, mem_ofPred_eq, f]
      refine ⟨by rwa [show 2*((z-x)/2) = z-x by ring], (x+z)/2, ?_, ?_⟩
      · rwa [show (x+z)/2 - (z-x)/2 = x by ring]
      · rwa [show (x+z)/2 + (z-x)/2 = z by ring]
  rw [eq]
  exact ((pk.prod pk).inter_right closed).image (by unfold f; fun_prop)

/-- The interpolated polygons and length limits inherit a midpoint
inclusion after compression, as needed in the two-level area bound. -/
theorem compressed_midpoint {P Q R : Set Plane} {L M N : ℝ}
    (hp : ∀ v ∈ P, ∀ w ∈ Q, ((v.1+w.1)/2, (v.2+w.2)/2) ∈ R)
    (hl : (L+M)/2 ≤ N) :
    ∀ v ∈ compressed P L, ∀ w ∈ compressed Q M,
      ((v.1+w.1)/2, (v.2+w.2)/2) ∈ compressed R N := by
  rintro v ⟨hv, x, hx, hx'⟩ w ⟨hw, y, hy, hy'⟩
  refine ⟨?_, (x+y)/2, ?_, ?_⟩
  · rw [abs_le] at hv hw ⊢
    dsimp
    constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]
  · convert hp _ hx _ hy using 1
    dsimp
    ring_nf
  · convert hp _ hx' _ hy' using 1
    dsimp
    ring_nf

theorem compressed_fiber {P : Set Plane} {L y l r : ℝ}
    (hp : fiber P y = Icc l r) :
    fiber (compressed P L) y =
      Icc (-(min L (r-l))/2) (min L (r-l)/2) := by
  ext u
  change (|2*u| ≤ L ∧ ∃ x : ℝ, x-u ∈ fiber P y ∧ x+u ∈ fiber P y) ↔ _
  simp only [hp, mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨ha,hb⟩, x, ⟨hc,hd⟩, he,hf⟩
    have h₁ : -(2*u) ≤ min L (r-l) := le_min (by linarith) (by linarith)
    have h₂ : 2*u ≤ min L (r-l) := le_min hb (by linarith)
    constructor <;> linarith
  · rintro ⟨ha,hb⟩
    have h₁ := min_le_left L (r-l)
    have h₂ := min_le_right L (r-l)
    refine ⟨⟨by linarith, by linarith⟩, (l+r)/2, ⟨?_,?_⟩, ?_,?_⟩ <;> linarith

/-- The two polygon areas measure the compressed region exactly. -/
theorem compressed_area {P : Set Plane} {L : ℝ} (hL : 0 ≤ L)
    (pk : IsCompact P) (pc : Convex ℝ P) :
    volume (compressed P L) + volume (overlap P L) = volume P := by
  have hcut := overlap_measurable pk L
  have hm := (compressed_compact pk L).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, Measure.prod_apply_symm hcut,
    Measure.prod_apply_symm pk.measurableSet,
    ← lintegral_add_left (measurable_measure_prodMk_right hm)]
  apply lintegral_congr
  intro y
  change volume (fiber (compressed P L) y) + volume (fiber (overlap P L) y) =
    volume (fiber P y)
  obtain ⟨l,r,hr⟩ := fiber_interval pk pc y
  rw [compressed_fiber hr, overlap_fiber hL hr, hr, Real.volume_Icc,
    Real.volume_Icc, Real.volume_Icc]
  rcases le_total (r-l) L with h|h
  · rw [min_eq_right h, ENNReal.ofReal_eq_zero.mpr
        (show r-L/2-(l+L/2) ≤ 0 by linarith), add_zero]
    congr 1
    ring
  · rw [min_eq_left h, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring

/-- One half-plane in doubled coordinates, including an uncertain unit
direction whose absolute scalar product is rounded up to D. -/
theorem shifted_cut {a b x y c u v L D : ℝ} (hl : 0 ≤ L)
    (hd : |a*u+b*v| ≤ D) (hp : a*x+b*y ≤ c-L*D) :
    a*(x-L*u)+b*(y-L*v) ≤ c ∧ a*(x+L*u)+b*(y+L*v) ≤ c := by
  obtain ⟨lo,hi⟩ := abs_le.mp hd
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left lo hl,
    mul_le_mul_of_nonneg_left hi hl]

#print axioms overlap_measurable
#print axioms fiber_interval
#print axioms overlap_fiber
#print axioms truncate
#print axioms pair_bound
#print axioms centered_area_bound
#print axioms hull_differences
#print axioms area_bound
#print axioms compressed_mono
#print axioms compressed_compact
#print axioms compressed_midpoint
#print axioms compressed_fiber
#print axioms compressed_area
#print axioms shifted_cut

end
end OrourkeSofa.Slices
