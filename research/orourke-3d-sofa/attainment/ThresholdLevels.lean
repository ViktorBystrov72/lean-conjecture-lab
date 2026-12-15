import SwitchBarriers
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Cuts at threshold levels

The record selection uses no regularity of the material profile.
The comparisons are in the signed coordinates of THRESHOLD_LEVELS.md
and LOW_THRESHOLD.md. The component and material arguments are separate.
-/

open Set

namespace OrourkeSofa.ThresholdLevels

/-- The slopes on every initial interval have infimum at most α.
A single radius compares against all smaller depths at once. -/
theorem record (f : ℝ → ℝ) (α ρ ε : ℝ) (pρ : 0 < ρ) (pe : 0 < ε)
    (nn : ∀ t ∈ Icc 0 ρ, 0 ≤ f t)
    (bound : sInf ((fun s => f s / s) '' Ioc 0 ρ) ≤ α) :
    ∃ R ∈ Ioc 0 ρ, ∀ s ∈ Icc 0 R, f R ≤ f s + α*(R-s) + ε*R := by
  let A := (fun s => f s / s) '' Ioc 0 ρ
  have ne : A.Nonempty := ⟨_,ρ,⟨pρ,le_rfl⟩,rfl⟩
  have low : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨s,⟨ps,hs⟩,rfl⟩
    exact div_nonneg (nn _ ⟨ps.le,hs⟩) ps.le
  obtain ⟨_,⟨R,hR,rfl⟩,hm⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf A) pe)
  have top := (div_lt_iff₀ hR.1).mp hm
  refine ⟨R,hR,?_⟩
  rintro s ⟨ps,hs⟩
  have bot : sInf A*s ≤ f s := by
    rcases ps.eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact nn _ ⟨le_rfl,pρ.le⟩
    exact (le_div_iff₀ h).mp (csInf_le low
      (show f s / s ∈ A from ⟨s,⟨h,hs.trans hR.2⟩,rfl⟩))
  change sInf A ≤ α at bound
  linarith only [top, bot, mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hs)]

/-- The supremum formula on a fixed positive excess level. -/
theorem tilt {ι : Type*} [Nonempty ι] (A b : ι → ℝ)
    (x x' k u v : ℝ) (le : u ≤ v) (cap : ∀ i, A i ≤ k)
    (old : ∀ i, u*A i-b i ≤ x)
    (new : x' = sSup (range (fun i => v*A i-b i))) :
    x'-x ≤ k*(v-u) := by
  rw [new, sub_le_iff_le_add]
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i,rfl⟩
  linarith only [old i, mul_le_mul_of_nonneg_right (cap i) (sub_nonneg.mpr le)]

/-- The lifted full tilt stays in the original interval. -/
theorem lift (l h W W₀ u v : ℝ) (hw : W ∈ Icc l h) (hz : W₀ ∈ Icc l h)
    (pu : 0 ≤ u) (pv : 0 < v) (ord : u ≤ v) :
    (u*W+(v-u)*W₀)/v ∈ Icc l h := by
  constructor
  · rw [le_div_iff₀ pv]
    linarith only [mul_le_mul_of_nonneg_left hw.1 pu,
      mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr ord)]
  · rw [div_le_iff₀ pv]
    linarith only [mul_le_mul_of_nonneg_left hw.2 pu,
      mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr ord)]

/-- A common comparison covers the lower point and, at α = 0, the
preserved upper excess. The quantities w and w' already include u and v. -/
theorem height (x x' w w' W k u v β z s R p h α f g e η : ℝ)
    (ord : u ≤ v) (nb : 0 ≤ β) (na : 0 ≤ α)
    (dx : x'-x ≤ k*(v-u)) (dw : w' = w+(v-u)*W)
    (rate : k*β+W*z ≤ -h*α)
    (level : h*(v-u) = R-p) (depth : p-η ≤ s)
    (profile : g ≤ f + α*(R-s) + e)
    (old : f+x*β+w*z ≤ e) :
    g+x'*β+w'*z ≤ 2*e+α*η := by
  rw [dw]
  linarith only [profile, old, mul_le_mul_of_nonneg_right dx nb,
    mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr ord),
    congrArg (fun t => t*α) level, mul_le_mul_of_nonneg_left depth na]

/-- On the curved boundary every threshold with U ≥ L has
nonincreasing transverse excess as the level increases. -/
theorem order (R L U u v Q : ℝ) (h : L ≤ U) (uv : u ≤ v) :
    R-(U-L)*v-Q ≤ R-(U-L)*u-Q := by
  linarith only [mul_le_mul_of_nonneg_left uv (sub_nonneg.mpr h)]

/-- An upper contact remains transversely obstructed below the
intervening level, on the indicated side of the partial tilt. -/
theorem upper (Q h a u v x y : ℝ) (nh : h ≤ 0) (pa : 0 ≤ a)
    (uv : u ≤ v) (xy : x ≤ y) :
    -Q+h*v-a*y ≤ -Q+h*u-a*x := by
  linarith only [mul_le_mul_of_nonpos_left uv nh, mul_le_mul_of_nonneg_left xy pa]

/-- A component cannot leave the open lower quadrant if it avoids
the two relevant half-lines, even when it contains no arcs. -/
theorem quadrant {X : Type*} [TopologicalSpace X] {C : Set X}
    {u x : X → ℝ} (hc : IsPreconnected C) (hu : ContinuousOn u C) (hx : ContinuousOn x C)
    (a b : ℝ) {q : X} (hq : q ∈ C) (uq : u q < a) (xq : x q < b)
    (rim : ∀ z ∈ C, u z = a → b ≤ x z)
    (avoid : ∀ z ∈ C, u z ≤ a → x z ≠ b) :
    ∀ z ∈ C, u z < a ∧ x z < b := by
  intro z hz
  by_contra bad
  have first : max (u q-a) (x q-b) < 0 := max_lt (sub_neg.mpr uq) (sub_neg.mpr xq)
  have last : 0 ≤ max (u z-a) (x z-b) := by
    by_contra! h
    exact bad ⟨sub_neg.mp (lt_of_le_of_lt (le_max_left _ _) h),
      sub_neg.mp (lt_of_le_of_lt (le_max_right _ _) h)⟩
  obtain ⟨p,hp,h⟩ := hc.intermediate_value₂ hq hz
    ((hu.sub (continuousOn_const (c := a))).sup (hx.sub (continuousOn_const (c := b))))
    (continuousOn_const (c := (0 : ℝ)))
    first.le last
  change max (u p-a) (x p-b) = 0 at h
  have up := sub_nonpos.mp ((le_max_left _ _).trans h.le)
  have xp := sub_nonpos.mp ((le_max_right _ _).trans h.le)
  have lt := lt_of_le_of_ne xp (avoid p hp up)
  rcases up.eq_or_lt with eq|l
  · exact (not_le.mpr lt) (rim p hp eq)
  exact (ne_of_lt (max_lt (sub_neg.mpr l) (sub_neg.mpr lt))) h

#print axioms record
#print axioms tilt
#print axioms lift
#print axioms height
#print axioms order
#print axioms upper
#print axioms quadrant

end OrourkeSofa.ThresholdLevels
