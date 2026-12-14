module

public import ConjectureLab.CollatzFluxRivals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A certificate for a whole interval of tail maxima

Only one successful path and a finite list of initial
segments returning to or below their starts are needed.
The maximizing time may change within the interval.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

theorem Drops.mono (h : Drops n x) (l : n ≤ B) : Drops B x := by
  obtain ⟨j,p,d,g⟩ := h
  exact ⟨j,p,d,fun i a => (g i a).trans l⟩

theorem bounded_below (h : ∀ z, 0 < z → z < x → Drops n z)
    (p : 0 < z) (l : z < x) (t : ℕ) : orbit shortcut t z ≤ n := by
  induction t using Nat.strong_induction_on generalizing z with
  | ind t ih =>
    obtain ⟨j,r,d,g⟩ := h z p l
    rcases lt_or_ge t j with a|a
    · exact g t a
    have b := ih (t-j) (by omega) (shortcut_positive p j) (d.trans_lt l)
    rwa [← shortcut_orbit_add,Nat.add_sub_of_le a] at b

theorem least_from_drops (h : ∀ z, 0 < z → z < x → Drops n z) : x ≤ least n := by
  obtain ⟨p,t,l⟩ := least_spec n
  exact le_of_not_gt fun b => l.not_ge (bounded_below h p b t)

structure Band (n x t l : ℕ) : Prop where
  pos : 0 < x
  smaller : x ≤ least n
  mass : supply (l+1) < carried t x
  rivals : ∀ z, x < z → z ≤ l → Drops n z

theorem Band.least_eq (c : Band n x t l) (a : n ≤ B) (b : B < orbit shortcut t x) :
    least B = x :=
  (Above.lower ⟨c.pos,t,b⟩).antisymm (c.smaller.trans (least_mono a))

theorem Band.source (c : Band n x t l) (a : n ≤ B) (b : B < orbit shortcut t x)
    (w : Optimal B z i) : z = x := by
  have u := w.bounds
  rw [c.least_eq a b] at u
  rcases eq_or_lt_of_le u.1 with e|e
  · exact e.symm
  rcases le_or_gt z l with d|d
  · exact ((c.rivals z e d).exclude a w).elim
  exact (c.mass.not_ge (((path_le_crest c.pos b).trans u.2).trans
    (supply_anti (Nat.succ_pos l) d))).elim

theorem Band.evaluate (c : Band n x t l) (a : n ≤ B) (b : B < orbit shortcut t x)
    (w : Crossing B x i) : ∀ z j, Optimal B z j ↔ z = x ∧ j = i := by
  have f : ∀ z j, Optimal B z j → z = x ∧ j = i := by
    intro z j g
    have e := c.source a b g
    subst z
    refine ⟨rfl,le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)⟩
    · exact w.high.not_ge (g.first.low i h)
    exact g.high.not_ge (w.low j h)
  obtain ⟨u,v,k⟩ := optimal_exists B
  obtain ⟨rfl,rfl⟩ := f u v k
  intro z j
  exact ⟨f z j,fun ⟨r,s⟩ => r.symm ▸ s.symm ▸ k⟩

end
end Flux
end ConjectureLab.Collatz
