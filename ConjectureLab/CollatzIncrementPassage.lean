module

public import ConjectureLab.CollatzIncrementBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From sublinear return and exit tests to a bound on every first visit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

theorem Barrier.reaches (h : Barrier m B D) (q : 0 < x) (l : x ≤ m) :
    ReachesOne step x :=
  bounded_hits q (h.bounded q l) fun _ p N c r w =>
    h.loops N w (r.trans_le (c.bound _ c.lap.start)) c.residue p (h.room.period c w)
      c.lap.long c.returns

theorem Barrier.deadline (h : Barrier m B D) (q : 0 < x) (l : x ≤ m) :
    ∃ t ≤ D, orbit shortcut t x = 1 :=
  h.room.visit q (h.reaches q l) (h.bounded q l)

theorem barriers (c : CollatzConjecture) (m : ℕ) :
    ∀ᶠ B in atTop, ∀ D, Budget B D → Barrier m B D := by
  have e : (0:ℝ) < 1/(32*m+1) := by positivity
  obtain ⟨A,b⟩ := (collatz_iff_mass.mp c).1 _ e
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop m] with B l r D h
  refine ⟨r,h,fun z _ g _ p _ v w => g.not_ge
    (known_only ⟨p,v,w⟩ (c z (by omega))),fun z f _ u => ?_⟩
  have a : ¬3 ∣ z := by omega
  exact (portion_le _ a).trans (b z (by omega) a trivial).le

theorem budget_iff {f : ℕ → ℕ} (h : ∀ᶠ B in atTop, Budget B (f B)) :
    CollatzConjecture ↔ ∀ m, ∃ B, Barrier m B (f B) := by
  constructor
  · intro c m
    obtain ⟨B,u,v⟩ := ((barriers c m).and h).exists
    exact ⟨B,u _ v⟩
  intro a x p
  obtain ⟨B,b⟩ := a x
  exact b.reaches p le_rfl

end
end ConjectureLab.Collatz.Increments
