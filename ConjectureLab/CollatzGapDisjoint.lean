module

public import ConjectureLab.CollatzGapComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating the actual state sets before a common first visit
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Coalescence Delays

variable {x y t i j a d N D : ℕ}

theorem index_le (u : Clock x t d) (v : Clock y t d) (l : j ≤ t)
    (e : orbit shortcut i x = orbit shortcut j y) : j ≤ i := by
  by_contra! q
  have r := u.before (by omega : i+(t-j) < t)
  rw [shortcut_orbit_add,e,← shortcut_orbit_add,Nat.add_sub_of_le l,v.path.1] at r
  exact (lt_irrefl _ r)

theorem equal_counts (u : Clock x t d) (v : Clock y t d) (l : i ≤ t)
    (e : orbit shortcut i x = orbit shortcut i y) : oddSteps i x = oddSteps i y := by
  have f := u.path.2.trans v.path.2.symm
  rw [← Nat.add_sub_of_le l,oddSteps_add,oddSteps_add i _ y,e] at f
  exact Nat.add_right_cancel f

theorem disjoint (u : Clock x t d) (v : Clock y t d) (l : a ≤ t)
    (p : oddSteps a x ≠ oddSteps a y) (s : i ≤ a) (r : j ≤ a) :
    orbit shortcut i x ≠ orbit shortcut j y := by
  intro e
  have q := (index_le u v (r.trans l) e).antisymm (index_le v u (s.trans l) e.symm)
  subst j
  apply p
  have f := equal_counts u v (s.trans l) e
  have m : Meet i x y := ⟨e,f⟩
  simpa only [Nat.add_sub_of_le s] using (m.advance (a-i)).2

/-- Two neighbours have the same first-visit clocks. The sets of shortcut
states up to and including N are disjoint, even at different indices. -/
def Late (d N D : ℕ) : Prop :=
  ∃ x t, D = t+d ∧ N < t ∧ Clock x t d ∧ Clock (x+1) t d ∧
    ∀ i ≤ N, ∀ j ≤ N, orbit shortcut i x ≠ orbit shortcut j (x+1)

theorem Late.down (p : Late d N D) (l : i ≤ N) : Late d i D := by
  obtain ⟨x,t,e,b,h,g,w⟩ := p
  exact ⟨x,t,e,l.trans_lt b,h,g,fun _ a _ b => w _ (a.trans l) _ (b.trans l)⟩

theorem Late.apart (p : Late d N D) : Apart d N := by
  obtain ⟨x,t,_,l,h,g,w⟩ := p
  exact ⟨x,h.pos,before_count h l.le,before_count g l.le,fun e => w N le_rfl N le_rfl e.1⟩

end
end ConjectureLab.Collatz.LongGap
