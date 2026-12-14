module

public import ConjectureLab.CollatzRoundShort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orbit classification and first arrival from ternary readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}
variable {D : ℕ}

theorem on_escape (p : 0 < x) (a : InjectiveOrbit x) (s : ℕ) :
    reading x s = 2*oddSteps s x :=
  prefix_index p (fun _ _ => lt_of_lt_of_le (by decide : 1 < 3145728)
    (misses p (escapes_miss p a))) (Function.Injective.injOn a)

theorem escape_iff (p : 0 < x) : InjectiveOrbit x ↔ ∀ s, ¬signal x s := by
  constructor
  · intro a s
    rw [signal,on_escape p a s]
    omega
  intro b
  by_contra r
  by_cases m : ReachesOne step x
  · obtain ⟨t,d,c⟩ := exists_clock p m
    obtain ⟨s,u,_⟩ := short_run c
    exact b s u.1
  obtain ⟨s,u,_⟩ := long_run p m r
  exact b s u.1

theorem visit_iff (p : 0 < x) (u : Onset x s) :
    ReachesOne step x ↔ ¬signal x (s+4) := by
  constructor
  · intro h
    obtain ⟨t,d,c⟩ := exists_clock p h
    exact four_later c u
  intro h
  by_contra m
  have r : ¬InjectiveOrbit x := fun a => (escape_iff p).mp a s u.1
  obtain ⟨i,w,_,l⟩ := long_run p m r
  rw [u.unique w] at h
  exact h (l 4 (by decide))

theorem cycle_iff (p : 0 < x) :
    (¬ReachesOne step x ∧ ¬InjectiveOrbit x) ↔ ∃ s, Onset x s ∧ signal x (s+4) := by
  constructor
  · rintro ⟨m,r⟩
    obtain ⟨s,w,_,l⟩ := long_run p m r
    exact ⟨s,w,l 4 (by decide)⟩
  rintro ⟨s,w,h⟩
  exact ⟨fun a => (visit_iff p w).mp a h,fun a => (escape_iff p).mp a s w.1⟩

/-- The reading three indices earlier still counts every odd input of the first trip. -/
theorem last_reading (c : Clock x t d) (w : Onset x s) :
    reading x (s-3) = 2*d := by
  obtain ⟨i,u,e,_⟩ := short_run c
  rw [w.unique u]
  have a : i-3 ≤ t := by omega
  have g : t-2 ≤ i-3 := by omega
  have l := (oddSteps_mono a x).trans_eq c.path.2
  have h := c.last_even.2.symm.trans_le (oddSteps_mono g x)
  have v : errorTerm (i-3) x ≤ errorTerm t x := error_mono c.pos a
  rw [below c.pos (by linarith only [v,first_bound c]),le_antisymm l h]

def depth (x s : ℕ) := Nat.clog 2 (x*6^(reading x (s-3)/2))

theorem decode (p : 0 < x) : Arrival x D ↔
    ∃ s, Onset x s ∧ ¬signal x (s+4) ∧ depth x s = D := by
  rw [Arrival,first_iff p]
  constructor
  · rintro ⟨t,d,c,rfl⟩
    obtain ⟨s,w,_⟩ := short_run c
    refine ⟨s,w,four_later c w,?_⟩
    rw [depth,last_reading c w,Nat.mul_div_cancel_left _ (by decide),integer_time c]
  rintro ⟨s,w,h,rfl⟩
  obtain ⟨t,d,c⟩ := exists_clock p ((visit_iff p w).mpr h)
  refine ⟨t,d,c,?_⟩
  rw [depth,last_reading c w,Nat.mul_div_cancel_left _ (by decide),integer_time c]

theorem by_readings : CollatzConjecture ↔
    ∀ x : ℕ, 0 < x → ∃ s, Onset x s ∧ ¬signal x (s+4) := by
  constructor
  · intro h x p
    obtain ⟨t,d,c⟩ := exists_clock p (h x p)
    obtain ⟨s,w,_⟩ := short_run c
    exact ⟨s,w,four_later c w⟩
  intro h x p
  obtain ⟨s,w,g⟩ := h x p
  exact (visit_iff p w).mpr g

end
end ConjectureLab.Collatz.Rounding
