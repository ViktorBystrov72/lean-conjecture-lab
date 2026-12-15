import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform angle argument and the dual comparison at a fixed vertex

See VERTEX_RIGIDITY.md. The signed height is along a chord of unit
normals after normalization. The two endpoint normals have dot product c.
-/

open Set
namespace OrourkeSofa.VertexRigidity

/-- If the ray initially lies below the graph and its final normal
supports at the initial point, it cannot end on or above the graph.
At any second intersection, support would bound the dot product of
the endpoint with the chord by c times the norm, which is at most one. -/
theorem no_return (height : ℝ → ℝ) (c u : ℝ)
    (hc : 0 ≤ c) (distinct : c < 1)
    (hu : 0 < u) (short : u ≤ 1) (down : height u < 0)
    (cont : ContinuousOn height (Icc u 1))
    (support : ∀ t ∈ Icc u 1, height t = 0 →
      ∃ r : ℝ, r ≤ 1 ∧ (1-t)*c+t ≤ c*r) :
    height 1 < 0 := by
  by_contra! up
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc short cont ⟨down.le,up⟩
  obtain ⟨r,hr,le⟩ := support t ht eq
  have pos := mul_pos (hu.trans_le ht.1) (sub_pos.mpr distinct)
  linarith only [pos, le, mul_le_mul_of_nonneg_left hr hc]

/-- After exclusion in a fixed angular neighborhood, the transverse
component beta is bounded below by b. The support test then gives a
uniform quadratic estimate on the tangent deficit L. -/
theorem deficit (α β b L W D K h : ℝ)
    (hb : 0 < b) (angle : b ≤ β) (nonneg : 0 ≤ L)
    (hw : 0 < W) (hd : 0 < D) (unit : α ≤ 1)
    (support : β*L ≤ α*D*W) (chart : D*W ≤ K*h^2) :
    0 ≤ α ∧ b*L ≤ K*h^2 := by
  have hβ := hb.trans_le angle
  have prod : 0 ≤ α*(D*W) := by
    rw [← mul_assoc]
    exact (mul_nonneg hβ.le nonneg).trans support
  refine ⟨nonneg_of_mul_nonneg_left prod (mul_pos hd hw), ?_⟩
  linarith only [mul_le_mul_of_nonneg_right angle nonneg, support,
    mul_le_mul_of_nonneg_right unit (mul_pos hd hw).le, chart]

/-- The two estimates, at good bases s and r, imply a single
Lipschitz bound without any uniformity of their Taylor remainders. -/
theorem two_bases (s r fs fr p q K : ℝ) (ord : s < r)
    (left : fs-p*(r-s)-fr ≤ K*(r-s)^2)
    (right : fr-q*(s-r)-fs ≤ K*(s-r)^2) : q-p ≤ 2*K*(r-s) := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ord)
  linarith only [left,right]

/-- A trial parameter on the way to a maximizer gives (5). Here P
is minus the derivative at the test parameter, and E is the deficit
in the dual optimization. -/
theorem dual (K P p E u : ℝ) (hk : 0 < K)
    (step : K*u = p-P)
    (trial : (p-P)*u - K*u^2/2 ≤ E) : (P-p)^2 ≤ 2*K*E := by
  rw [show P-p = -(K*u) by linarith only [step]]
  rw [← step] at trial
  linarith only [mul_le_mul_of_nonneg_left trial hk.le]

/-- A plane violated by an addition is below the lowest point of
the forbidden arc at this base. The trial depth has been dropped. -/
theorem erased (C t E Y d c β : ℝ)
    (hc : 0 < c) (hy : 0 < Y) (hd : 0 < d)
    (pos : 0 ≤ C) (height : Y ≤ 2*β*d) (small : 4*β < c)
    (depth : c*t^2 ≤ C) (bad : C < (t-E)*Y) (ne : 0 ≤ E) :
    0 < t ∧ t + E < d := by
  have gt : 0 < t-E := pos_of_mul_pos_left (pos.trans_lt bad) hy.le
  have ht : 0 < t := by linarith
  have top : c*t < Y := by
    apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [depth, bad, mul_nonneg ne hy.le]
  refine ⟨ht, ?_⟩
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [top, height, mul_lt_mul_of_pos_right small hd,
    mul_pos hc gt]

#print axioms no_return
#print axioms deficit
#print axioms two_bases
#print axioms dual
#print axioms erased

end OrourkeSofa.VertexRigidity
