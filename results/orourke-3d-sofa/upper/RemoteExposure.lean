import SectionSpan
import RemoteSlices
import RemoteBands
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One meeting time controls every other longitudinal section

Work in an arbitrary orthonormal basis of the transverse square plane.
The first coordinate is along the chosen slicing axis. All pairs of
points of a superlevel set on the same slice are compared at an actual
meeting of the two windows for the point farther along the axis.

The geometric reduction from rotations to the real window data, and
the subsequent numerical integration, are in REMOTE_EXPOSURE.md.
-/

namespace OrourkeSofa.Exposure
open Set MeasureTheory

noncomputable section

def phi (m : ℝ) := (1 - Real.sqrt (m^2-1)) / m

/-- The interval cover is too short if a strict gap persists. -/
theorem must_meet (S : Set ℝ) {t u v : ℝ} (L R a b : ℝ → ℝ)
    (h : ENNReal.ofReal t < volume S) (ht : 0 ≤ t) (times : u ≤ v)
    (cont : ContinuousOn (fun s => (L s + a s + (R s - b s)) / 2) (Icc u v))
    (cover : ∀ s ∈ Icc u v, S ⊆ Icc (L s) (L s+a s) ∪ Icc (R s-b s) (R s))
    (start : b u ≤ t/2) (finish : a v ≤ t/2) :
    ∃ s ∈ Icc u v, R s - L s ≤ a s + b s := by
  by_contra! hgap
  have h₁ := no_window_switch S u v L R a b times
    (fun s hs => by linarith [hgap s hs]) cont cover
  refine h.not_ge ((measure_mono h₁).trans ((measure_union_le _ _).trans ?_))
  rw [Real.volume_Icc,Real.volume_Icc]
  calc
    _ ≤ ENNReal.ofReal (t/2) + ENNReal.ofReal (t/2) :=
      add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
        (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
      have h₂ : 0 ≤ t/2 := by linarith
      rw [← ENNReal.ofReal_add h₂ h₂,add_halves]

/-- At the two ends of the yaw interval one of the scaled components is
one. The worst linear extrapolation occurs at such an end. -/
theorem angular_bound {m x y : ℝ} (hm : 1 ≤ m)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x^2+y^2 = 1)
    (hx' : m*x ≤ 1) (hy' : m*y ≤ 1) :
    x+y-2*m*(x*y) ≤ phi m := by
  have mp : 0 < m := by linarith
  have huv : (m*x)^2+(m*y)^2=m^2 := by
    rw [mul_pow,mul_pow,← mul_add,hc,mul_one]
  have x₀ : 0 ≤ m*x := mul_nonneg mp.le hx
  have y₀ : 0 ≤ m*y := mul_nonneg mp.le hy
  have h₁ : 0 ≤ 1-(m*x)^2 := by nlinarith
  have h₂ : 0 ≤ 1-(m*y)^2 := by nlinarith
  have hr : Real.sqrt (m^2-1) ≤ m*x*(m*y) := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg x₀ y₀,?_⟩
    rw [mul_pow]
    linarith [mul_nonneg h₁ h₂]
  rw [phi,le_div_iff₀ mp]
  linarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

/-- L and R are the two outer cuts on the line at v. The corresponding
outer span on the line at w is D. The last equation is the affine
difference formula, with z the projected transverse displacement. -/
theorem meeting_strip {t k m x y κ L R D z a b : ℝ}
    (hm : 1 ≤ m) (scale : k*t = 2*m) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x^2+y^2 = 1)
    (hx' : m*x ≤ 1) (hy' : m*y ≤ 1) (hk : k ≤ κ) (hk₀ : 0 ≤ κ)
    (meet : R-L ≤ a+b) (length : κ*(x*y)*(a+b) = x+y)
    (other : t ≤ D) (diff : z = κ*(x*y)*((R-L)-D)) :
    z ≤ phi m := by
  have hxy := mul_nonneg hx hy
  have flow := mul_le_mul_of_nonneg_left meet (mul_nonneg hk₀ hxy)
  have step : 2*m ≤ κ*D := by
    rw [← scale]
    exact mul_le_mul hk other ht hk₀
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left step hxy])
    (angular_bound hm hx hy hc hx' hy')

/-- Fubini does not require connected sections. Bounds on ordered pairs
in each horizontal fiber and on the transverse projection suffice. -/
theorem sliced_area {E : Set (ℝ × ℝ)} (he : MeasurableSet E)
    {w b u : ℝ} (hw : 0 ≤ w)
    (width : ∀ q ∈ E, q.2 ∈ Icc u (u+b))
    (span : ∀ x y z : ℝ, (x,z) ∈ E → (y,z) ∈ E → y ≤ x → x-y ≤ w) :
    volume E ≤ ENNReal.ofReal (w*b) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm he]
  calc
    _ ≤ ∫⁻ z, (Icc u (u+b)).indicator (fun _ => ENNReal.ofReal w) z ∂volume := by
      apply lintegral_mono
      intro z
      by_cases h : z ∈ Icc u (u+b)
      · rw [indicator_of_mem h]
        refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
        intro x hx y hy
        rw [edist_dist,Real.dist_eq]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total y x with hxy|hxy
        · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact span x y z hx hy hxy
        · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
          exact span y x z hy hx hxy
      · rw [indicator_of_notMem h]
        have H : (fun x => (x,z)) ⁻¹' E = ∅ := by
          exact eq_empty_iff_forall_notMem.mpr (fun x hx => h (width (x,z) hx))
        change volume ((fun x => (x,z)) ⁻¹' E) ≤ 0
        rw [H,measure_empty]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Icc,Real.volume_Icc,
        add_sub_cancel_left,ENNReal.ofReal_mul hw]

abbrev Plane := ℝ × ℝ

/-- The data on a single yaw interval for one layer. No relation between
the intervals chosen for different layers is required. -/
structure Arc (t k m c : ℝ) (E : Set Plane) where
  start : ℝ
  stop : ℝ
  times : start ≤ stop
  L : ℝ → Plane → ℝ
  R : ℝ → Plane → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  kap : ℝ → ℝ
  shape : Plane → Set ℝ
  large : ∀ v ∈ E, ENNReal.ofReal t < volume (shape v)
  first : b start ≤ t/2
  last : a stop ≤ t/2
  continuous : ∀ v ∈ E, ContinuousOn
    (fun s => (L s v + a s + (R s v - b s)) / 2) (Icc start stop)
  windows : ∀ v ∈ E, ∀ s ∈ Icc start stop,
    shape v ⊆ Icc (L s v) (L s v+a s) ∪ Icc (R s v-b s) (R s v)
  beyond : ∀ v ∈ E, ∀ s ∈ Icc start stop, shape v ⊆ Icc (L s v) (R s v)
  angles : ∀ s ∈ Icc start stop, 0 ≤ x s ∧ 0 ≤ y s ∧ (x s)^2+(y s)^2=1 ∧
    m*x s ≤ 1 ∧ m*y s ≤ 1 ∧ k ≤ kap s ∧ kap s*(x s*y s)*(a s+b s)=x s+y s
  slope : ∀ s ∈ Icc start stop, ∀ v ∈ E, ∀ w ∈ E, v.2=w.2 → w.1 ≤ v.1 →
    c*(v.1-w.1) ≤ kap s*(x s*y s)*((R s v-L s v)-(R s w-L s w))

/-- At each v the meeting time works simultaneously for every w on
its transverse slice on the side with smaller first coordinate. -/
theorem exposure_span {E : Set Plane} {t k m c : ℝ}
    (ht : 0 < t) (hk : 0 < k) (scale : k*t=2*m) (hm : 1 ≤ m)
    (hc : 0 < c) (data : Arc t k m c E) :
    ∀ i j l : ℝ, (i,l) ∈ E → (j,l) ∈ E → j ≤ i → i-j ≤ phi m / c := by
  intro i j l hv hw hji
  let v := (i,l)
  let w := (j,l)
  obtain ⟨s,hs,hmeet⟩ := must_meet (data.shape v)
    (fun r => data.L r v) (fun r => data.R r v) data.a data.b (data.large v hv)
    ht.le data.times (data.continuous v hv) (data.windows v hv) data.first data.last
  have hother : t ≤ data.R s w - data.L s w := by
    have hlarge := (data.large w hw).trans_le (measure_mono (data.beyond w hw s hs))
    rw [Real.volume_Icc] at hlarge
    exact le_of_not_gt (fun h => hlarge.not_ge (ENNReal.ofReal_le_ofReal h.le))
  obtain ⟨hx,hy,unit,hx',hy',hscl,hlen⟩ := data.angles s hs
  rw [le_div_iff₀ hc,mul_comm]
  exact (data.slope s hs v hv w hw rfl hji).trans
    (meeting_strip hm scale ht.le hx hy unit hx' hy' hscl (hk.le.trans hscl)
      hmeet hlen hother rfl)

theorem phi_nonneg {m : ℝ} (hm : 1 ≤ m) (hup : m^2 ≤ 2) : 0 ≤ phi m := by
  have h : Real.sqrt (m^2-1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  exact div_nonneg (sub_nonneg.mpr h) (by linarith)

theorem exposure_area {E : Set Plane} (he : MeasurableSet E)
    {t k m c b u : ℝ} (ht : 0 < t) (hk : 0 < k) (scale : k*t=2*m)
    (hm : 1 ≤ m) (hup : m^2 ≤ 2) (hc : 0 < c)
    (width : ∀ v ∈ E, v.2 ∈ Icc u (u+b)) (data : Arc t k m c E) :
    volume E ≤ ENNReal.ofReal ((phi m / c)*b) :=
  sliced_area he (div_nonneg (phi_nonneg hm hup) hc.le) width
    (exposure_span ht hk scale hm hc data)

/-- Apply the meeting argument and the polygon enclosure on the same
slice. L may be a rounded or interpolated upper bound for the span. -/
theorem exposure_polygon {E P : Set Plane} (he : MeasurableSet E)
    {t k m c L : ℝ} (ht : 0 < t) (hk : 0 < k) (scale : k*t=2*m)
    (hm : 1 ≤ m) (hup : m^2 ≤ 2) (hc : 0 < c)
    (data : Arc t k m c E) (cap : phi m / c ≤ L)
    (pk : IsCompact P) (pc : Convex ℝ P)
    (diff : ∀ v ∈ E, ∀ w ∈ E, ((v.1-w.1)/2, (v.2-w.2)/2) ∈ P) :
    volume E + volume (Slices.overlap P L) ≤ volume P := by
  refine Slices.area_bound ((div_nonneg (phi_nonneg hm hup) hc.le).trans cap) he pk pc diff ?_
  intro y x hx z hz h
  exact (exposure_span ht hk scale hm hc data x z y hx hz h).trans cap

/-- A strict comparison with every other point is available because
the layer uses a strict section length threshold. -/
theorem strict_meeting {t k m x y κ L R D z a b : ℝ}
    (hm : 1 ≤ m) (scale : k*t = 2*m) (ht : 0 ≤ t)
    (hx : 0 < x) (hy : 0 < y) (hc : x^2+y^2 = 1)
    (hx' : m*x ≤ 1) (hy' : m*y ≤ 1) (hk : k ≤ κ) (hk₀ : 0 < κ)
    (meet : R-L ≤ a+b) (length : κ*(x*y)*(a+b) = x+y)
    (other : t < D) (diff : z = κ*(x*y)*((R-L)-D)) :
    z < phi m := by
  have hxy := mul_pos hx hy
  have flow := mul_le_mul_of_nonneg_left meet (mul_pos hk₀ hxy).le
  have step : 2*m < κ*D := by
    rw [← scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk ht)
      (mul_lt_mul_of_pos_left other hk₀)
  exact lt_of_lt_of_le (by linarith [mul_lt_mul_of_pos_left step hxy])
    (angular_bound hm hx.le hy.le hc hx' hy')

/-- In the marked basis a meeting at v controls every earlier
cross-section, with a common pair of wall coefficients for all w. -/
theorem exposure_bands {E : Set Plane} (he : MeasurableSet E)
    {t k m c w h a b : ℝ} (ht : 0 < t) (hk : 0 < k) (scale : k*t=2*m)
    (hm : 1 ≤ m) (hup : m^2 ≤ 2) (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (box : E ⊆ Icc 0 w ×ˢ Icc 0 h) (data : Arc t k m c E)
    (faces : ∀ s ∈ Icc data.start data.stop,
      0 < data.x s ∧ 0 < data.y s ∧ ∃ u v : ℝ,
      (∀ p ∈ E, ∀ q ∈ E, u*(p.1-q.1)+v*(p.2-q.2) =
        data.kap s*(data.x s*data.y s)*
          ((data.R s p-data.L s p)-(data.R s q-data.L s q))) ∧
      (0 ≤ v → phi m*(1-u)+max 0 (-u)*max 0 (w-phi m) ≤ v*a) ∧
      (v < 0 → phi m*(1-u)+max 0 (-u)*max 0 (w-phi m) ≤ -v*b)) :
    volume E ≤ ENNReal.ofReal (phi m*h + max 0 (w-phi m)*(a+b)) := by
  apply Bands.exposed_area he box (phi_nonneg hm hup) hh ha hb
  intro p hp
  obtain ⟨s,hs,meet⟩ := must_meet (data.shape p)
    (fun r => data.L r p) (fun r => data.R r p) data.a data.b (data.large p hp)
    ht.le data.times (data.continuous p hp) (data.windows p hp) data.first data.last
  obtain ⟨hx,hy,u,v,hface,lo,hi⟩ := faces s hs
  refine ⟨u,v,?_,lo,hi⟩
  intro q hq
  obtain ⟨_,_,unit,hx',hy',hscl,hlen⟩ := data.angles s hs
  have hother : t < data.R s q - data.L s q := by
    have large := (data.large q hq).trans_le (measure_mono (data.beyond q hq s hs))
    rw [Real.volume_Icc] at large
    exact lt_of_not_ge fun h => large.not_ge (ENNReal.ofReal_le_ofReal h)
  exact strict_meeting hm scale ht.le hx hy unit hx' hy' hscl (hk.trans_le hscl)
    meet hlen hother (hface p hp q hq)

/-- The adaptive lower endpoint for the scaled level guarantees
that the whole yaw interval is reached. -/
theorem yaw_margin {k P m : ℝ} (hk : 0 < k) (hm : 0 ≤ m)
    (bound : k^2 ≤ 1-P^2) (range : k^2 < (2*k^2-1)*m^2) :
    1 < m ∧ P^2/(1-P^2) < 1-1/m^2 := by
  have hkp : 0 < k^2 := by positivity
  have hu : k^2 ≤ 1 := by linarith [sq_nonneg P]
  have h₁ : 1 < m := by
    by_contra! bad
    have m₂ : m^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg m),
      mul_le_mul_of_nonneg_left m₂ hkp.le]
  refine ⟨h₁, lt_of_le_of_lt (b := (1-k^2)/k^2) ?_ ?_⟩
  · rw [div_le_div_iff₀ (hkp.trans_le bound) hkp]
    linarith
  · have hmp : 0 < m^2 := by nlinarith
    rw [show 1-1/m^2 = (m^2-1)/m^2 by rw [sub_div,div_self hmp.ne'],
        div_lt_div_iff₀ hkp hmp]
    linarith

/-- Derive the affine comparison from the two outside wall equations.
Here the first coordinate is measured along the slicing axis, the
common second-coordinate and translation terms are X and Y, and
the world rows have components A and B along that axis. -/
theorem wall_slope {κ x y X Y A B i j Li Lj Ri Rj c : ℝ}
    (ri : κ*x*Ri + A*i + X = 1) (rj : κ*x*Rj + A*j + X = 1)
    (li : κ*y*Li + B*i + Y = 0) (lj : κ*y*Lj + B*j + Y = 0)
    (dot : c ≤ -y*A+x*B) (order : j ≤ i) :
    c*(i-j) ≤ κ*(x*y)*((Ri-Li)-(Rj-Lj)) := by
  refine (mul_le_mul_of_nonneg_right dot (sub_nonneg.mpr order)).trans ?_
  linarith only [congrArg (fun t => y*t) ri, congrArg (fun t => y*t) rj,
    congrArg (fun t => x*t) li, congrArg (fun t => x*t) lj]

/-- The material point obeys the two outside walls and the inner
disjunction. The two windows may overlap. -/
theorem wall_windows {Ax Ay L R X Y s a b : ℝ}
    (hx : 0 < Ax) (hy : 0 < Ay)
    (hr : Ax*R + X = 1) (hl : Ay*L + Y = 0)
    (ha : Ay*a = 1) (hb : Ax*b = 1)
    (ox : Ax*s + X ≤ 1) (oy : 0 ≤ Ay*s + Y)
    (inner : 0 ≤ Ax*s + X ∨ Ay*s + Y ≤ 1) :
    s ∈ Icc L R ∧ s ∈ Icc L (L+a) ∪ Icc (R-b) R := by
  have hL : L ≤ s := le_of_mul_le_mul_left (by linarith) hy
  have hR : s ≤ R := le_of_mul_le_mul_left (by linarith) hx
  refine ⟨⟨hL,hR⟩,?_⟩
  rcases inner with h|h
  · exact Or.inr ⟨le_of_mul_le_mul_left (by rw [mul_sub]; linarith) hx,hR⟩
  · exact Or.inl ⟨hL,le_of_mul_le_mul_left (by rw [mul_add]; linarith) hy⟩

/-- Remove either sign of the marked transverse correction. The
arguments N and V are scalar products with the doubled difference.
The caller can retain the full dependence of H on that difference. -/
theorem projected_strip {N V lam γ p H κ t b : ℝ}
    (hl : 0 ≤ lam) (hg : 0 ≤ γ) (hp : 0 ≤ p)
    (own : |V| ≤ b)
    (given : |lam*N+γ*p*V| ≤ 1+2*γ*(H-κ*t)) :
    lam*|N| ≤ 1+γ*(2*H-2*κ*t+p*b) := by
  have hv := mul_le_mul_of_nonneg_left own (mul_nonneg hg hp)
  rw [← abs_of_nonneg (mul_nonneg hg hp), ← abs_mul,abs_of_nonneg (mul_nonneg hg hp)] at hv
  have bound := abs_sub (lam*N+γ*p*V) (γ*p*V)
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hl] at bound
  linarith

/-- Unit projection width on the levels used by the meeting comparison. -/
theorem unit_projection {κ p q lam t c N : ℝ}
    (hk : 0 < κ) (hk' : κ ≤ 1)
    (hp : p ≤ 24/100) (hq : 0 ≤ q) (hq' : q ≤ 24/100)
    (hl : 0 ≤ lam) (unit : lam^2+q^2=1)
    (hc : c ≤ 1414214/1000000) (level : 2 ≤ κ*t)
    (strip : lam*|N| ≤ 1+(q/κ)*(2*c-2*κ*t+p)) :
    |N| ≤ 1 := by
  have pos : 0 < lam := by nlinarith
  have base : 1-q/2 ≤ lam := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right hq' hq]
  have b : 2*c-2*κ*t+p ≤ -(κ/2) := by linarith
  have h := mul_le_mul_of_nonneg_left b (div_nonneg hq hk.le)
  rw [mul_neg,← mul_div_assoc,div_mul_cancel₀ _ hk.ne'] at h
  exact le_of_mul_le_mul_left (by linarith) pos

#print axioms strict_meeting
#print axioms exposure_bands
#print axioms wall_slope
#print axioms wall_windows
#print axioms projected_strip
#print axioms unit_projection
#print axioms phi_nonneg
#print axioms exposure_span
#print axioms exposure_area
#print axioms exposure_polygon
#print axioms yaw_margin
#print axioms must_meet
#print axioms angular_bound
#print axioms meeting_strip
#print axioms sliced_area

end
end OrourkeSofa.Exposure
