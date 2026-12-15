import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A connected replacement and separating tests at a switch

The compact relation can associate an entire replacement network with
every point of one removed component. The remaining statements give the
interval alternative and the comparisons in SWITCH_BARRIERS.md and
SWITCH_FIBERS.md. The choice of trace and limiting triples is geometric.
-/

open Set

namespace OrourkeSofa.SwitchBarriers

/-- A compact graph above a connected image with connected fibers is connected. -/
theorem graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S : Set X} (hs : IsCompact S) {f : X → Y} (hf : Continuous f)
    (base : IsPreconnected (f '' S))
    (fiber : ∀ y ∈ f '' S, IsPreconnected {x ∈ S | f x = y}) :
    IsPreconnected S := by
  apply isPreconnected_closed_iff.mpr
  rintro U V hu hv cov ⟨a, ha, au⟩ ⟨b, hb, bv⟩
  have sub : f '' S ⊆ f '' (S ∩ U) ∪ f '' (S ∩ V) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases cov hx with u|v
    · exact Or.inl ⟨x, ⟨hx,u⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx,v⟩, rfl⟩
  obtain ⟨y, hy, ⟨x, ⟨hx,xu⟩, xy⟩, ⟨z, ⟨hz,zv⟩, zy⟩⟩ :=
    isPreconnected_closed_iff.mp base _ _ ((hs.inter_right hu).image hf).isClosed
      ((hs.inter_right hv).image hf).isClosed sub
      ⟨_, ⟨a,ha,rfl⟩, a, ⟨ha,au⟩, rfl⟩ ⟨_, ⟨b,hb,rfl⟩, b, ⟨hb,bv⟩, rfl⟩
  obtain ⟨q, ⟨hq,_⟩, both⟩ := isPreconnected_closed_iff.mp (fiber y hy) U V hu hv
    (fun _ h => cov h.1) ⟨x,⟨hx,xy⟩,xu⟩ ⟨z,⟨hz,zy⟩,zv⟩
  exact ⟨q,hq,both⟩

/-- Either a single height test fails on the entire interval, or two
tests of opposite slopes fail together somewhere on the interval. -/
theorem two_tests {ι : Type*} (h s : ι → ℝ) (a b e : ℝ)
    (hab : a ≤ b) (bad : ∀ x ∈ Icc a b, ∃ i, e < h i + s i * x) :
    (∃ i, ∀ x ∈ Icc a b, e < h i + s i * x) ∨
    ∃ i j x, x ∈ Icc a b ∧ s i < 0 ∧ 0 < s j ∧
      e < h i + s i * x ∧ e < h j + s j * x := by
  classical
  by_cases all : ∃ i, ∀ x ∈ Icc a b, e < h i + s i * x
  · exact Or.inl all
  right
  let neg : Set ℝ := {x | ∃ i, s i < 0 ∧ e < h i + s i * x}
  let pos : Set ℝ := {x | ∃ i, 0 < s i ∧ e < h i + s i * x}
  have op (p : ι → Prop) :
      IsOpen {x : ℝ | ∃ i, p i ∧ e < h i + s i * x} := by
    simp only [ofPred_exists, ofPred_and]
    apply isOpen_iUnion
    intro i
    by_cases hi : p i
    · simp only [hi, ofPred_true, univ_inter]
      exact isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul continuous_id))
    · simp [hi]
  have cov : Icc a b ⊆ neg ∪ pos := by
    intro x hx
    obtain ⟨i,hi⟩ := bad x hx
    rcases lt_trichotomy (s i) 0 with l|z|r
    · exact Or.inl ⟨i,l,hi⟩
    · exact False.elim (all ⟨i,fun y _ => by simpa [z] using hi⟩)
    · exact Or.inr ⟨i,r,hi⟩
  have left : a ∈ neg := by
    obtain ⟨i,hi⟩ := bad a (left_mem_Icc.mpr hab)
    refine ⟨i,?_,hi⟩
    by_contra! ge
    exact all ⟨i,fun _ hx => hi.trans_le
      (add_le_add_right (mul_le_mul_of_nonneg_left hx.1 ge) _)⟩
  have right : b ∈ pos := by
    obtain ⟨i,hi⟩ := bad b (right_mem_Icc.mpr hab)
    refine ⟨i,?_,hi⟩
    by_contra! ge
    exact all ⟨i,fun _ hx => hi.trans_le
      (add_le_add_right (mul_le_mul_of_nonpos_left hx.2 ge) _)⟩
  obtain ⟨x,hx,⟨i,si,hi⟩,⟨j,sj,hj⟩⟩ :=
    isPreconnected_Icc neg pos (op (fun i => s i < 0)) (op (fun i => 0 < s i))
      cov ⟨a,left_mem_Icc.mpr hab,left⟩ ⟨b,right_mem_Icc.mpr hab,right⟩
  exact ⟨i,j,x,hx,si,sj,hi,hj⟩

/-- The separating weighted sum is constant as the tilt varies.
The two positive weights here have not been normalized. -/
theorem weighted (b c s t e x : ℝ) (neg : s < 0) (pos : 0 < t)
    (l : e < b+s*x) (r : e < c+t*x) (w : ℝ) :
    (t-s)*e < t*(b+s*w) + (-s)*(c+t*w) := by
  linarith only [mul_lt_mul_of_pos_left l pos, mul_lt_mul_of_pos_left r (neg_pos.mpr neg)]

/-- A component cannot cross a continuous gap, allowing a common error. -/
theorem separated {X : Type*} [TopologicalSpace X] {C : Set X} (hc : IsPreconnected C)
    {H T x : X → ℝ} (hh : ContinuousOn H C) (ht : ContinuousOn T C)
    (hx : ContinuousOn x C) {a b : X} (ha : a ∈ C) (hb : b ∈ C)
    (e : ℝ) (gap : ∀ z ∈ C, H z + 2*e < T z)
    (test : ∀ z ∈ C, x z ≤ H z + e ∨ T z ≤ x z + e)
    (lo : x a ≤ H a + e) (hi : T b ≤ x b + e) : False := by
  obtain ⟨z,hz,eq⟩ := hc.intermediate_value₂ ha hb (hx.add hx) (hh.add ht)
    (by change x a + x a ≤ H a + T a; linarith [gap a ha])
    (by change H b + T b ≤ x b + x b; linarith [gap b hb])
  change x z + x z = H z + T z at eq
  rcases test z hz with h|h <;> linarith [gap z hz]

/-- Lowering the level cannot close a gap with these slopes. -/
theorem lower (A D r u h q : ℝ) (ord : A ≤ D) (band : u ≤ r) :
    (A*r-q)-(D*r-h) ≤ (A*u-q)-(D*u-h) := by
  linarith only [mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr band)]

/-- At a hole in the projected graph the averaged height responds
strictly to the partial tilt. -/
theorem response (b t x y : ℝ) (ord : x ≤ y) (gap : b+t*x < b+t*y) :
    0 < t := by
  by_contra! n
  linarith only [mul_le_mul_of_nonpos_left ord n, gap]

/-- Averaging the height tests after passing a positive ratio is impossible
when two slopes cancel and the averaged end coordinate is positive. -/
theorem opposite (k x y u v w s t : ℝ) (pk : 0 < k) (ps : 0 ≤ s) (pt : 0 ≤ t)
    (mean : 0 < s*x+t*y) (cancel : s*u+t*v = 0)
    (a : k*x+w*u ≤ 0) (b : k*y+w*v ≤ 0) : False := by
  linarith only [mul_pos pk mean, congrArg (fun z => w*z) cancel,
    mul_nonpos_of_nonneg_of_nonpos ps a, mul_nonpos_of_nonneg_of_nonpos pt b]

#print axioms graph
#print axioms two_tests
#print axioms weighted
#print axioms separated
#print axioms lower
#print axioms response
#print axioms opposite

end OrourkeSofa.SwitchBarriers
