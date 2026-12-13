module

public import ConjectureLab.Pack18.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A cyclic list of supporting lines certifies a projection bound

Only successive pairs are inspected. We require a positive determinant at
each vertex, including the last-to-first pair. No assumption that the list is
a simple polygon or that the supplied intersections are feasible is needed.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

noncomputable def Plane.side (l : Plane) (a b : ℝ) := l.x*b - l.y*a
noncomputable def Plane.along (l : Plane) (a b : ℝ) := l.x*a + l.y*b

private noncomputable def zone (x : ℝ) : Nat := if x < 0 then 0 else if x = 0 then 1 else 2

private def Before (a b : ℝ) (l r : Plane) : Prop :=
  zone (l.side a b) < zone (r.side a b) ∨
  zone (l.side a b) = zone (r.side a b) ∧
    l.along a b / l.side a b < r.along a b / r.side a b

private theorem next_before {l r s : Plane} {a b : ℝ}
    (p : Before a b l r) (q : Before a b r s) : Before a b l s := by
  rcases p with h | ⟨h,i⟩ <;> rcases q with k | ⟨k,j⟩
  · exact .inl (h.trans k)
  · exact .inl (lt_of_lt_of_eq h k)
  · exact .inl (lt_of_eq_of_lt h k)
  · exact .inr ⟨h.trans k,i.trans j⟩

private theorem progress {l r : Plane} {a b : ℝ} (det : 0 < l.det r)
    (outside : ¬ (0 ≤ l.side a b ∧ r.side a b ≤ 0)) : Before a b l r := by
  have pos : 0 < a^2+b^2 := by
    by_contra! h
    have ha : a=0 := by nlinarith only [h,sq_nonneg b]
    have hb : b=0 := by nlinarith only [h,sq_nonneg a]
    exact outside (by simp [Plane.side,ha,hb])
  have step : l.along a b * r.side a b < r.along a b * l.side a b := by
    have e : r.along a b * l.side a b - l.along a b * r.side a b =
        l.det r * (a^2+b^2) := by
      unfold Plane.side Plane.along Plane.det
      ring
    exact sub_pos.mp (e.symm ▸ mul_pos det pos)
  rcases lt_trichotomy (l.side a b) 0 with h|h|h
  · rcases lt_or_ge (r.side a b) 0 with j|j
    · refine .inr ⟨by simp [zone,h,j],?_⟩
      rw [← neg_div_neg_eq (l.along a b) (l.side a b),
        ← neg_div_neg_eq (r.along a b) (r.side a b),
        div_lt_div_iff₀ (neg_pos.mpr h) (neg_pos.mpr j),neg_mul_neg,neg_mul_neg]
      exact step
    · left
      simp only [zone,h,ite_true,not_lt.mpr j,ite_false]
      split <;> decide
  · have j : 0 < r.side a b := lt_of_not_ge fun hh => outside ⟨h.ge,hh⟩
    left
    simp [zone,h,not_lt.mpr j.le,j.ne']
  · have j : 0 < r.side a b := lt_of_not_ge fun hh => outside ⟨h.le,hh⟩
    exact .inr ⟨by simp [zone,not_lt.mpr h.le,h.ne',not_lt.mpr j.le,j.ne'],
      (div_lt_div_iff₀ h j).2 step⟩

theorem Meets.upper {l r : Plane} {p : Vertex} {x y a b : ℝ}
    (m : Meets l r p) (hl : l.Holds x y) (hr : r.Holds x y)
    (inside : 0 ≤ l.side a b ∧ r.side a b ≤ 0) :
    a*x+b*y ≤ a*p.x+b*p.y := by
  apply le_of_mul_le_mul_left _ m.positive
  have L := mul_le_mul_of_nonneg_left (hl.trans (le_of_eq m.left.symm))
    (neg_nonneg.mpr inside.2)
  have R := mul_le_mul_of_nonneg_left (hr.trans (le_of_eq m.right.symm)) inside.1
  unfold Plane.side at L R
  unfold Plane.det
  linarith only [L,R]

def visit (f : Vertex → Bool) (first : Plane) : Plane → List Plane → Bool
  | prev, [] => crossing prev first f
  | prev, i::rest => crossing prev i f && visit f first i rest

def cycle (f : Vertex → Bool) : List Plane → Bool
  | [] => false
  | i::rest => visit f i i rest

def Enclosed (f : Vertex → Bool) (x y : ℝ) : Prop :=
  ∀ a b : ℝ, ∃ v, v.Bounds ∧ f v ∧ a*x+b*y ≤ a*v.x+b*v.y

private theorem visit_bound {f : Vertex → Bool} {first prev : Plane} {ps : List Plane}
    {x y a b : ℝ} (ok : visit f first prev ps)
    (h0 : first.Holds x y) (h1 : prev.Holds x y) (h2 : ∀ p ∈ ps, p.Holds x y)
    (bad : ¬ ∃ v, v.Bounds ∧ f v ∧ a*x+b*y ≤ a*v.x+b*v.y) :
    Before a b prev first := by
  have step (l r : Plane) (hl : l.Holds x y) (hr : r.Holds x y) (h : crossing l r f) :
      Before a b l r := by
    obtain ⟨p,hp,m,hf⟩ := crossing_sound h
    exact progress m.positive fun inside => bad ⟨p,hp,hf,m.upper hl hr inside⟩
  induction ps generalizing prev with
  | nil => exact step _ _ h1 h0 ok
  | cons l ls ih =>
    rw [visit,Bool.and_eq_true] at ok
    have hl := h2 l List.mem_cons_self
    exact next_before (step _ _ h1 hl ok.1) (ih ok.2 hl (fun p hp => h2 p (.tail _ hp)))

theorem cycle_sound {f : Vertex → Bool} {ps : List Plane} {x y : ℝ}
    (ok : cycle f ps) (h : ∀ p ∈ ps, p.Holds x y) : Enclosed f x y := by
  cases ps with
  | nil => simp [cycle] at ok
  | cons first rest =>
    intro a b
    by_contra bad
    have firstH := h first List.mem_cons_self
    have impossible := visit_bound (first:=first) (prev:=first) (ps:=rest) ok firstH firstH
      (fun p hp => h p (.tail _ hp)) bad
    exact (by simp [Before] at impossible)

end ConjectureLab.Pack18.Clip
