import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Choosing an oblique side from three low points of a continuum

Use coordinates u = t and v = −s. Height is u+v, and reflection
interchanges u,v and negates the base. See SMOOTH_CROSSINGS.md.
-/

open Set
namespace OrourkeSofa.ObliqueCuts

variable {E : Type*} [TopologicalSpace E] {F : Set E}

def Covers (F : Set E) (u v : E → ℝ) (x R : ℝ) :=
  ∀ a ∈ Icc (x+R) (x+49*R), ∃ p ∈ F, u p = a ∧ u p+v p ≤ 100*R

/-- A single intermediate value test at the corner of two missing
coordinate levels suffices, even when the continuum has no path. -/
theorem projection {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v)
    (conn : IsPreconnected F) {x R : ℝ} (hr : 0 < R)
    {p q : E} (hp : p ∈ F) (hq : q ∈ F)
    (center : u p-v p = 2*x) (low : u p+v p ≤ R)
    (far : x+50*R ≤ u q ∨ -x+50*R ≤ v q) :
    Covers F u v x R ∨ Covers F v u (-x) R := by
  by_contra bad
  obtain ⟨h₁,h₂⟩ := not_or.mp bad
  unfold Covers at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨a,⟨ha,ha'⟩,na⟩ := h₁
  obtain ⟨b,⟨hb,hb'⟩,nb⟩ := h₂
  let f (z : E) := max (u z-a) (v z-b)
  have hf : Continuous f := (hu.sub continuous_const).max (hv.sub continuous_const)
  have h : (0:ℝ) ∈ Icc (f p) (f q) := by
    refine ⟨max_le (by linarith) (by linarith), ?_⟩
    rcases far with l|r
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  obtain ⟨z,hz,eq⟩ := conn.intermediate_value hp hq hf.continuousOn h
  unfold f at eq
  rcases le_total (u z-a) (v z-b) with le|le
  · rw [max_eq_right le] at eq
    have bad' := nb z hz (by linarith)
    linarith
  · rw [max_eq_left le] at eq
    have bad' := na z hz (by linarith)
    linarith

/-- The cut is based at −v p. The comparison at constant v uses
all first coordinates between −v p−l and u p. -/
def Side (F : Set E) (u v : E → ℝ) (x R l : ℝ) :=
  ∃ p ∈ F, u p+v p ≤ R ∧ |u p-x| ≤ 20*R ∧ |-v p-x| ≤ 20*R ∧
    ∀ a ∈ Icc (-v p-l) (u p), ∃ z ∈ F, u z = a ∧ u z+v z ≤ 100*R ∧
      u p+v p-(u p-a)/2 ≤ u z+v z

theorem select_side {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v)
    (compact : IsCompact F) (pos : ∀ p ∈ F, 0 ≤ u p+v p)
    {x R l : ℝ} (hr : 0 < R) (hl : l ≤ R)
    {b : E} (hb : b ∈ F) (low : u b+v b ≤ R)
    (left : x+10*R ≤ u b) (right : u b ≤ x+13*R)
    (coverage : Covers F u v x R) : Side F u v x R l := by
  let f (z : E) := u z + v z + |u z-u b|/2
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨p,hp,hmin⟩ := compact.exists_isMinOn ⟨b,hb⟩ cont.continuousOn
  have bd : u p+v p+|u p-u b|/2 ≤ R := by
    have le : f p ≤ f b := hmin hb
    simpa [f] using le.trans (show f b ≤ R by simpa [f] using low)
  have nn := pos p hp
  have ab := abs_nonneg (u p-u b)
  have lo := neg_le_abs (u p-u b)
  have hi := le_abs_self (u p-u b)
  refine ⟨p,hp,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  intro a ha
  obtain ⟨lower,upper⟩ := ha
  obtain ⟨z,hz,eq,small⟩ := coverage a ⟨by linarith, by linarith⟩
  refine ⟨z,hz,eq,small,?_⟩
  have comp : f p ≤ f z := hmin hz
  unfold f at comp
  have tri := abs_sub_le (u z) (u p) (u b)
  rw [abs_of_nonpos (show u z - u p ≤ 0 by linarith)] at tri
  linarith

/-- The outer low points supply an endpoint in whichever projection
the topological test selects. -/
theorem three_points {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v)
    (conn : IsPreconnected F) (compact : IsCompact F)
    (pos : ∀ p ∈ F, 0 ≤ u p+v p)
    {x R l : ℝ} (hr : 0 < R) (hl : l ≤ R)
    {p q a b : E} (hp : p ∈ F) (hq : q ∈ F) (ha : a ∈ F) (hb : b ∈ F)
    (center : u p-v p = 2*x) (low : u p+v p ≤ R)
    (far : x+50*R ≤ u q ∨ -x+50*R ≤ v q)
    (alow : u a+v a ≤ R) (blow : u b+v b ≤ R)
    (aleft : 10*R ≤ x-(u a-v a)/2) (aright : x-(u a-v a)/2 ≤ 12*R)
    (bleft : 10*R ≤ (u b-v b)/2-x) (bright : (u b-v b)/2-x ≤ 12*R) :
    Side F u v x R l ∨ Side F v u (-x) R l := by
  rcases projection hu hv conn hr hp hq center low far with h|h
  · have hn := pos b hb
    exact Or.inl (select_side hu hv compact pos hr hl hb blow (by linarith) (by linarith) h)
  · have hn := pos a ha
    have pos' : ∀ z ∈ F, 0 ≤ v z + u z := by
      intro z hz
      rw [add_comm]
      exact pos z hz
    exact Or.inr (select_side hv hu compact pos' hr hl ha (by linarith)
      (by linarith) (by linarith) h)

#print axioms projection
#print axioms select_side
#print axioms three_points

end OrourkeSofa.ObliqueCuts
