module

public import ConjectureLab.CollatzResidueThreshold
public import ConjectureLab.CollatzDelayPositions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least fixed point and the two ways the test could fail
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays

theorem slot_time (c : Clock x t d) : slot x d = t :=
  slot_unique (integer_window c).1 (integer_window c).2

theorem clock_fixed (c : Clock x t d) : update x d = d := by
  rw [update,slot_time c,c.path.2]

/-- A one-sided comparison at any proposed count decides which side
of the true count it is on, whenever there is a first visit. -/
theorem compare_count (c : Clock x t d) : update x j ≤ j ↔ d ≤ j := by
  constructor
  · intro h
    by_contra! e
    have a := slot_strict c.pos e
    rw [slot_time c] at a
    exact (first_cross c).2 _ a (slot_cross h)
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have a := slot_shift x d k
  rw [slot_time c] at a
  exact (oddSteps_mono a x).trans_eq (c.laps k).1

theorem recover_count (c : Clock x t d) (l : d ≤ n) : guesses x n = d := by
  rw [guesses_stable (clock_fixed c).le l]
  exact le_antisymm (guesses_le (clock_fixed c).le _)
    ((compare_count c).mp (fixed_after (clock_fixed c).le).le)

theorem escaped_iff (p : 0 < x) : InjectiveOrbit x ↔ ∀ d, d < update x d := by
  constructor
  · intro u d
    by_contra! h
    obtain ⟨t,i,c⟩ := exists_clock p
      (crossing_simple p (slot_cross h) (Function.Injective.injOn u))
    have e : t = t+2*1 := u (c.path.1.trans (c.laps 1).2.symm)
    omega
  intro g
  by_contra m
  obtain ⟨d,l⟩ := crosses_iff_fixed.mp (repeated_crosses p m)
  exact (g d).ne l.symm

theorem no_escape_counts : NoEscape ↔ ∀ x : ℕ, 0 < x → ∃ d, update x d = d := by
  refine ⟨fun xh x p => crosses_iff_fixed.mp (repeated_crosses p (xh x p)),?_⟩
  intro h x p i
  obtain ⟨d,w⟩ := h x p
  exact ((escaped_iff p).mp i d).ne w.symm

theorem guesses_escape (p : 0 < x) :
    (∀ n, n ≤ guesses x n) ↔ ∀ B, ∃ j, ∀ i ≥ j, B ≤ orbit shortcut i x := by
  rw [← injectiveOrbit_iff_escape,escaped_iff p]
  constructor
  · intro h d
    by_contra! u
    exact Nat.not_succ_le_self d ((h (d+1)).trans (guesses_le u _))
  exact guesses_grow

/-- A stable iterate is automatically the least fixed point. -/
theorem stop_hit (p : 0 < x) (w : update x (guesses x n) = guesses x n) :
    ReachesOne step x ↔ Clock x (slot x (guesses x n)) (guesses x n) := by
  constructor
  · intro u
    obtain ⟨t,d,c⟩ := exists_clock p u
    have e := le_antisymm (guesses_le (clock_fixed c).le n) ((compare_count c).mp w.le)
    rwa [e,slot_time c]
  exact fun c => ⟨_,c.first.2.1⟩

theorem stop_cycle (p : 0 < x) (w : update x (guesses x n) = guesses x n)
    (bad : orbit shortcut (slot x (guesses x n)) x ≠ 1) :
    ∃ i j, i < j ∧ j < slot x (guesses x n) ∧
      orbit shortcut i x = orbit shortcut j x ∧
      2 < orbit shortcut i x ∧
      ∃ a, 0 < a ∧ orbit step a (orbit shortcut i x) = orbit shortcut i x ∧
        ¬ReachesOne step (orbit shortcut i x) := by
  have m : ¬ReachesOne step x := fun r => bad ((stop_hit p w).mp r).path.1
  have f : ¬ Set.InjOn (fun i => orbit shortcut i x) ↑(range (slot x (guesses x n))) :=
    fun g => m (crossing_simple p (slot_cross w.le) g)
  have a : ∃ i j, i < j ∧ j < slot x (guesses x n) ∧
      orbit shortcut i x = orbit shortcut j x := by
    by_contra! l
    apply f
    intro i hi j hj g
    rcases lt_trichotomy i j with h|h|h
    · exact (l i j h (mem_range.mp hj) g).elim
    · exact h
    exact (l j i h (mem_range.mp hi) g.symm).elim
  obtain ⟨i,j,l,h,e⟩ := a
  have q : 2 < orbit shortcut i x :=
    (by decide : 2 < 16384).trans_le (miss_large p m i)
  have v : orbit shortcut (j-i) (orbit shortcut i x) = orbit shortcut i x := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le l.le,e]
  obtain ⟨b,g,z⟩ := path_exact.mp
    (show Path (j-i) (oddSteps (j-i) (orbit shortcut i x)) (orbit shortcut i x)
      (orbit shortcut i x) from ⟨v,rfl⟩)
  exact ⟨i,j,l,h,e,q,_,by omega,cycle_test q (by omega : 0 < j-i) g z⟩

end
end ResidueBounds
end ConjectureLab.Collatz
