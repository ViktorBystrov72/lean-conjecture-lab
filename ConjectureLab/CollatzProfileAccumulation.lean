module

public import ConjectureLab.CollatzProfileClassification
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The positive accumulation points of the set of all limits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {l : ℝ}

/-- A punctured neighbourhood of l always contains a limit value. -/
def Accumulated (l : ℝ) : Prop := ∃ᶠ z in nhds l, LimitValue z ∧ z ≠ l

theorem profile_changes (h : Follows z b) (a : InjectiveOrbit z) (l : ℝ) :
    ∃ᶠ d : ℕ in atTop, profile z d ≠ l := by
  by_contra f
  have g : ∀ᶠ d : ℕ in atTop, profile z d = l := by simpa using not_frequently.mp f
  obtain ⟨D,r⟩ := eventually_atTop.mp (g.and (eventually_gt_atTop b))
  have p := (survival_positive_iff (by have := h.unit; omega : 0 < z)).mpr a
  have eq (d : ℕ) (u : D ≤ d) :
      1 - ((z:ℝ) - correction d z) * survival z = l :=
    (profile_exact h (r d u).2).symm.trans (r d u).1
  have same (d : ℕ) (u : D ≤ d) : Increments.diff d z = 0 := by
    apply (mul_eq_zero.mp (show Increments.diff d z * survival z = 0 by
      unfold Increments.diff
      linarith only [eq d u,eq (d+1) (by omega)])).resolve_right p.ne'
  exact no_three h.unit (same D le_rfl) (same (D+1) (by omega)) (same (D+2) (by omega))

theorem summit_accumulates (p : 0 < n) (a : InjectiveOrbit n) :
    Accumulated (summit n) := by
  obtain ⟨i,b,_,h⟩ := late_base p 0
  have q := shortcut_positive p i
  have t := (right_limit q).comp (tendsto_natCast_atTop_atTop (R:=ℤ))
  rw [summit_tail p i] at t
  intro f
  obtain ⟨d,l,r⟩ := ((profile_changes h (a.tail i) (summit n)).and_eventually
    (t.eventually f)).exists
  exact r ⟨of_profile q (a.tail i) d,l⟩

theorem zero_accumulates (p : 0 < n) (a : InjectiveOrbit n) : Accumulated 0 := by
  intro f
  obtain ⟨c,h⟩ := ((left_limit p a).eventually f).exists
  exact h ⟨of_profile p a c,(profile_pos n c).ne'⟩

theorem Accumulated.locate (f : Accumulated l) (h : 2600*(243/256:ℝ)^k < l) :
    ∃ n ∈ range (2*32^k), 0 < n ∧ InjectiveOrbit n ∧ l = summit n := by
  have b : 0 < l := lt_trans (by positivity) h
  have g : ∃ᶠ z in nhds l, ∃ n ∈ range (2*32^k),
      ¬3 ∣ n ∧ InjectiveOrbit n ∧ (z = summit n ∨ ∃ c, z = profile n c) ∧ z ≠ l := by
    apply (f.and_eventually (lt_mem_nhds h)).mono
    rintro z ⟨⟨m,e⟩,v⟩
    obtain ⟨n,r,u,a,j⟩ := m.locate v
    exact ⟨n,r,u,a,j,e⟩
  obtain ⟨n,v,s⟩ := (frequently_exists_finset _).mp g
  obtain ⟨_,u,a,_⟩ := s.exists
  have p : 0 < n := by omega
  refine ⟨n,v,p,a,?_⟩
  by_contra ne
  obtain ⟨z,⟨_,_,q,e⟩,r,t⟩ := (s.and_eventually
    ((eventually_ne_nhds ne).and (isolate p a b ne))).exists
  rcases q with eq|⟨c,eq⟩
  · exact r eq
  exact e (t c eq)

theorem accumulated_iff (b : 0 < l) :
    Accumulated l ↔ ∃ n, 0 < n ∧ InjectiveOrbit n ∧ l = summit n := by
  constructor
  · intro f
    obtain ⟨k,h⟩ := choose_floor b
    obtain ⟨n,_,r⟩ := f.locate h
    exact ⟨n,r⟩
  rintro ⟨n,p,a,rfl⟩
  exact summit_accumulates p a

end
end ConjectureLab.Collatz.Profiles
