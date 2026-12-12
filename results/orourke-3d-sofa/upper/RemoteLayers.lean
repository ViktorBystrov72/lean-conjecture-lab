import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sections at two distant turns

Local scalar implications used in REMOTE_LAYERS.md. The input lengths in
the first lemma are those of the occupied negative and positive halves.
The last lemma is applied to the two areas at a pair of symmetric levels.
Brunn–Minkowski, integration and the integer box enumeration are separate.
-/

namespace OrourkeSofa.RemoteLayers

/-- Both halves are used. Their missing middle costs twice the half-gap
even when the occupied sets in the halves are disconnected. -/
theorem missing_middle (a c g x y l r u : ℝ)
    (hx : -a ≤ x) (hy : y ≤ a)
    (hl : l ≤ min c (max 0 (-g-x))) (hr : r ≤ min c (max 0 (y-g)))
    (hc : c ≤ u) (hu : u < l+r) :
    u+2*g ≤ y-x ∧ u-(a-2*g) ≤ y ∧ u-(a-2*g) ≤ -x := by
  obtain ⟨hlc, hlx⟩ := le_min_iff.mp hl
  obtain ⟨hrc, hry⟩ := le_min_iff.mp hr
  have h₁ : l ≤ -g-x := (le_max_iff.mp hlx).resolve_left (by linarith)
  have h₂ : r ≤ y-g := (le_max_iff.mp hry).resolve_left (by linarith)
  constructor
  · linarith
  constructor <;> linarith

/-- The two end tests for an additional slab imply its translated bound
on a superlevel of section length. -/
theorem endpoint_slab (w A γ f u x y : ℝ)
    (hg : 0 ≤ γ) (hx : u-f ≤ -x) (hy : u-f ≤ y)
    (hlo : -A ≤ w + γ*x) (hhi : w + γ*y ≤ A) :
    |w| ≤ A + γ*(f-u) := by
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx hg,
    mul_le_mul_of_nonneg_left hy hg]

/-- Formula (6) on the high part. The same offset b occurs at both
material locations. -/
theorem centered_high (F G b A γ c u a d : ℝ)
    (hg : 0 ≤ γ)
    (hf : |F-b| ≤ A + γ*(c-|a-c|-u))
    (hh : |G-b| ≤ A + γ*(c-|d-c|-u)) :
    |(F-G)/2| ≤ A + γ*(c-|(a-d)/2|-u) := by
  have dist (x y z : ℝ) : |(x-y)/2| ≤ (|x-z|+|y-z|)/2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h := abs_sub (x-z) (y-z)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  have h := mul_le_mul_of_nonneg_left (dist a d c) hg
  linarith [dist F G b]

/-- At the low levels the two locations in the transverse square leave
this much freedom in their mean coordinate. -/
theorem midpoint_room (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |(x+y)/2| ≤ 1/2 - |(x-y)/2| := by
  obtain ⟨_,_⟩ := abs_le.mp hx
  obtain ⟨_,_⟩ := abs_le.mp hy
  rw [abs_le]
  constructor
  · have h : |(x-y)/2| ≤ 1/2+(x+y)/2 := by rw [abs_le]; constructor <;> linarith
    linarith
  · have h : |(x-y)/2| ≤ 1/2-(x+y)/2 := by rw [abs_le]; constructor <;> linarith
    linarith

/-- Two marks, with independent window lengths c₁,c₂, on the same two
material lines. The common span on each line cancels. -/
theorem paired_strip (D E D' E' σ σ' c₁ c₂ t : ℝ)
    (d : σ ≤ D ∧ D ≤ σ+2*c₁-t) (e : σ ≤ E ∧ E ≤ σ+2*c₂-t)
    (d' : σ' ≤ D' ∧ D' ≤ σ'+2*c₁-t) (e' : σ' ≤ E' ∧ E' ≤ σ'+2*c₂-t) :
    2*|((D-E)-(D'-E'))/4| ≤ c₁+c₂-t := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h : |(D-E)-(D'-E')| ≤ 2*(c₁+c₂-t) := by
    rw [abs_le]
    constructor <;> linarith [d.1,d.2,e.1,e.2,d'.1,d'.2,e'.1,e'.2]
  linarith

/-- Width (7) by subtraction of the two absolute bounds (5). -/
theorem centered_span (a b c w s : ℝ)
    (ha : w ≤ 2*a ∧ 2*a ≤ 2*c+w/2*(s-1))
    (hb : w ≤ 2*b ∧ 2*b ≤ 2*c+w/2*(s-1)) :
    2*|(a-b)/2| ≤ c + w/4*(s-3) := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h : |a-b| ≤ c+w/4*(s-3) := by
    rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  linarith

/-- The two numerical margins for the forced angle and for the sign
of the coefficient in (7). -/
theorem yaw_margins (m : ℝ) (hm : 211/200 ≤ m) :
    1/10 < 1 - 1/m^2 ∧ 1/Real.sqrt (m^2-1) < 3 := by
  have hs : (211/200:ℝ)^2 ≤ m^2 := by nlinarith
  have hp : 0 < m^2 := by nlinarith
  have ht : 1/3 < Real.sqrt (m^2-1) :=
    (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1/3)).mpr (by nlinarith)
  constructor
  · have h : 1/m^2 < 9/10 := (div_lt_iff₀ hp).mpr (by nlinarith)
    linarith
  · exact (div_lt_iff₀ (by linarith : 0 < Real.sqrt (m^2-1))).mpr (by linarith)

/-- The arithmetic of (9). The product inequality follows from the
Minkowski midpoint inclusion, and also covers an empty slice. -/
theorem symmetric_pair (x y L M : ℝ)
    (hl : 0 < L) (hx : x ≤ L) (hy : y ≤ L) (hm : x*y ≤ M^2) :
    (x+y)/2 ≤ M + (L-M)^2/(2*L) := by
  have h := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  field_simp
  nlinarith

#print axioms missing_middle
#print axioms endpoint_slab
#print axioms centered_high
#print axioms midpoint_room
#print axioms paired_strip
#print axioms centered_span
#print axioms yaw_margins
#print axioms symmetric_pair

end OrourkeSofa.RemoteLayers
