import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Closed-cover and scalar steps for CHORD_BALL.md. The variables F
and G describe the two closed alternatives for one material point.
-/

open Set

namespace OrourkeSofa.ChordBall

/-- The second label supplies F at a switch. -/
theorem crossing {X : Type*} [TopologicalSpace X] {S A D F G : Set X}
    (conn : IsPreconnected S) (ha : IsClosed A) (hd : IsClosed D)
    (hf : IsClosed F) (hg : IsClosed G) (labels : S ⊆ A ∪ D)
    (gate : S ∩ A ⊆ F ∪ G) (shared : S ∩ D ⊆ F)
    (entry : (S ∩ (A ∩ G)).Nonempty) (exit : (S ∩ D).Nonempty) :
    (S ∩ (A ∩ (F ∩ G))).Nonempty := by
  have cover : S ⊆ A ∩ G ∪ (D ∪ (A ∩ F)) := by
    intro x hx
    rcases labels hx with a|d
    · rcases gate ⟨hx,a⟩ with f|g
      · exact Or.inr (Or.inr ⟨a,f⟩)
      · exact Or.inl ⟨a,g⟩
    · exact Or.inr (Or.inl d)
  obtain ⟨y,ys,yd⟩ := exit
  obtain ⟨x,xs,⟨xa,xg⟩,xv⟩ := isPreconnected_closed_iff.mp conn
    _ _ (ha.inter hg) (hd.union (ha.inter hf)) cover entry ⟨y,ys,Or.inl yd⟩
  refine ⟨x,xs,xa,?_,xg⟩
  rcases xv with d|⟨_,f⟩
  · exact shared ⟨xs,d⟩
  · exact f

/-- A scalar support bound at both hull points. -/
theorem support {a b p : ℝ} (ha : a-p ≤ 1) (hb : b-p ≤ 1) :
    (a-b)^2 ≤ (2+(2*p-a-b))^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- d is twice the distance to the midpoint, u is sqrt 2. -/
theorem ball {x y z s t d u : ℝ}
    (hx : x^2 ≤ (2+s)^2) (hy : y^2 ≤ (2+t)^2) (hz : z^2 ≤ 1)
    (hd : s^2+t^2 ≤ d^2) (hn : 0 ≤ d) (hu : 0 < u) (h : u^2 = 2) :
    x^2+y^2+z^2 ≤ 1+(2*u+d)^2 := by
  have a : (s+t)^2 ≤ (u*d)^2 := by
    rw [mul_pow, h]
    nlinarith [sq_nonneg (s-t)]
  have b : s+t ≤ u*d := by
    by_contra! bad
    nlinarith [mul_nonneg hu.le hn]
  nlinarith

theorem clearance {L r d u : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hu : 0 < u)
    (root : (2*u+2*r)^2 = L^2-1) (hb : L^2 ≤ 1+(2*u+d)^2) : 2*r ≤ d := by
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < 4*u+2*r+d by linarith)]

theorem diameter {L d u : ℝ} (hu : 0 < u) (h : u^2 = 2) (hn : 0 ≤ d)
    (hs : d ≤ 2*u) (hb : L^2 ≤ 1+(2*u+d)^2) : L^2 ≤ 33 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 6*u+d by linarith)]

/-- For s < S compare the two values of s - sqrt(s^2 - 1). -/
theorem decreasing {s S t T : ℝ}
    (hs : 0 < s) (hS : s < S) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (sm : t^2 = s^2-1) (big : T^2 = S^2-1) : S-T < s-t := by
  have a : t < s := by nlinarith
  have b : T < S := by nlinarith
  have c : (S-s)*(T+t) < (S-s)*(S+s) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_right (show T-t ≤ S-s by linarith)
    (show 0 ≤ T+t by linarith)]

/-- The increase of the radius dominates a shift of the center. -/
theorem nested {s S t T d D : ℝ} (inc : S-T < s-t) (shift : D ≤ d+(S-s)/2) :
    D-T/2 < d-t/2 := by
  linarith

#print axioms crossing
#print axioms support
#print axioms ball
#print axioms clearance
#print axioms diameter
#print axioms decreasing
#print axioms nested

end OrourkeSofa.ChordBall
