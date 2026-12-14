module

public import ConjectureLab.CollatzContactPeriod
public import ConjectureLab.CollatzDelayExamples
public import ConjectureLab.CollatzTallySection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transferring the first visit across a meeting
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Delays Fusion

private theorem ordinary (a b x : ℕ) :
    orbit step (a+b) x = orbit step b (orbit step a x) := by
  induction a generalizing x with
  | zero => simp [orbit]
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem above (p : Path t j x y) (u : 2 < y) :
    AboveUntil (t+j) x 1 := by
  have v := Peaks.source_pos (show 0 < y by omega) p.1
  rw [← p.2]
  apply expand_above
  intro i l
  have a := shortcut_positive v i
  by_contra! b
  have g := Tally.past_one (show orbit shortcut i x = 1 by omega) l.le
  exact u.not_ge (p.1 ▸ g)

theorem arrival_iff (p : Path t j x y) (u : 2 < y) :
    Arrival x D ↔ ∃ n, D=t+j+n ∧ Arrival y n := by
  have e : orbit step (t+j) x = y := by rw [← p.2,Periods.expand,p.1]
  have h := above p u
  constructor
  · rintro ⟨g,b⟩
    have v : t+j ≤ D := le_of_not_gt fun l => g.not_gt (h _ l)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le v
    rw [ordinary,e] at g
    refine ⟨n,rfl,g,fun i a => ?_⟩
    have f := b (t+j+i) (by omega)
    rwa [ordinary,e] at f
  rintro ⟨n,rfl,g,b⟩
  refine ⟨by rwa [ordinary,e],fun i a => ?_⟩
  rcases lt_or_ge i (t+j) with l|l
  · exact h i l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [ordinary,e]
  exact b k (by omega)

/-- The first-visit relation includes the case where neither
trajectory reaches 1. No subtraction of natural numbers is used. -/
theorem transfer (p : Path t j x y) (q : Path s i z y) (u : 2 < y) :
    Arrival x D ↔ ∃ N, Arrival z N ∧ D+s+i=N+t+j := by
  simp only [arrival_iff p u,arrival_iff q u]
  constructor
  · rintro ⟨n,rfl,l⟩
    exact ⟨s+i+n,⟨n,rfl,l⟩,by omega⟩
  rintro ⟨N,⟨n,rfl,l⟩,e⟩
  exact ⟨n,by omega,l⟩

end
end Contacts
end ConjectureLab.Collatz
