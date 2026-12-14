module

public import ConjectureLab.CollatzContactReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Necessary comparisons for both sources and an actual least counterexample
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Restricted.pass (f : Restricted x) (a : oddSteps t x ≤ x+64)
    (b : Separated x (oddSteps t x)) (h : ℕ) : Pass t h x := by
  have w := f.winner a (show Path t (oddSteps t x) x (orbit shortcut t x) from
    ⟨rfl,rfl⟩) b
  constructor
  · intro z s i p _
    rw [← p.2]
    exact w.upper (Set.mem_univ _) p.1
  intro z s i p _ e
  exact f.tie a (show Path t (oddSteps t x) x (orbit shortcut t x) from ⟨rfl,rfl⟩) p e

structure LeastMiss (x : ℕ) : Prop where
  pos : 0 < x
  miss : ¬ ReachesOne step x
  past : ∀ z < x, 0 < z → ReachesOne step z

theorem least_miss (f : ¬ CollatzConjecture) : ∃ x, LeastMiss x := by
  classical
  unfold CollatzConjecture at f
  push Not at f
  exact ⟨Nat.find f,(Nat.find_spec f).1,(Nat.find_spec f).2,
    fun z l p => by_contra fun g => Nat.find_min f l ⟨p,g⟩⟩

theorem LeastMiss.large (w : LeastMiss x) : 8192 ≤ x :=
  le_of_not_gt fun l => w.miss (Tally.small_reaches w.pos l)

theorem LeastMiss.cheapest (w : LeastMiss x) (t B : ℕ) :
    Cheapest B (orbit shortcut t x) x := by
  intro z s i p _
  by_contra! a
  have v := Peaks.source_pos (shortcut_positive w.pos t) p.1
  exact w.miss (reachesOne_of_shortcut_meeting p.1.symm (w.past z a v))

theorem LeastMiss.pass (w : LeastMiss x) (a : 2^t*3^h ≤ x) :
    Pass t h (x%(2^t*3^h)) := (pass_large a).mpr (w.cheapest _ _)

theorem LeastMiss.high (w : LeastMiss x) (u : 3^(oddSteps t x+h) ≤ orbit shortcut t x) :
    Pass t h x := (w.cheapest t _).best ⟨rfl,rfl⟩ (Nat.le_add_right _ _) u

theorem Pass.nonfall (w : Pass t h x) (a : i ≤ t) : 2^i ≤ 3^oddSteps i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  have l := w.prefix.maximal (at_start _) (Nat.zero_le _)
  rw [gain,gain,pow_zero,pow_zero,div_one,one_le_div (by positivity)] at l
  exact_mod_cast l

theorem odd_class (u : 2^t ∣ x+1) (v : 3^h ∣ x) (p : 2^t*3^h ≤ x) :
    Pass t h x := by
  rw [pass_iff p]
  intro z s i q a
  by_contra! l
  have e := meeting_odd_run_cost u v l q.1.symm
  rw [q.2] at e
  have := oddSteps_le t x
  omega

theorem surviving_class (t h : ℕ) : ∃ r < 2^t*3^h, Pass t h r := by
  obtain ⟨r,a,u,v⟩ := odd_run_residue t h
  refine ⟨r,a,(pass_shift 1).mp ?_⟩
  rw [mul_one]
  exact odd_class (by rw [add_assoc]; exact dvd_add (dvd_mul_right _ _) u)
    (dvd_add (dvd_mul_left _ _) v) (Nat.le_add_right _ _)

theorem recurrence_example (n D : ℕ) :
    Delays.Arrival (64*n+15) D ↔ ∃ N, Delays.Arrival (54*n+13) N ∧ D=N+8 := by
  have p := shift_path (show Path 6 4 15 20 by unfold Partners.Path; decide +kernel) (le_refl 4) n
  have q := shift_path (show Path 1 1 13 20 by unfold Partners.Path; decide +kernel) (show 1 ≤ 4 by decide) n
  have e := transfer (D := D) p q (by omega)
  norm_num [index] at e
  rw [e]

end
end Contacts
end ConjectureLab.Collatz
