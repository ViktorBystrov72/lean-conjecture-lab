module

public import ConjectureLab.CollatzQueryIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single endpoint distinguishes an exact target count and an overshoot
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Query

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds Joint Delays

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Start two halvings earlier to retain the final 4, 2, 1 at the test time. -/
def marker (x j : ℕ) := orbit shortcut (slot x j) (4*x)

theorem shift_start (x : ℕ) : shortcut (4*x) = 2*x := by
  rw [shortcut,ite_eq_left (by omega)]
  omega

theorem shift_two (x i : ℕ) : orbit shortcut (i+2) (4*x) = orbit shortcut i x := by
  rw [orbit,shift_start,orbit,(Flux.even_rule _).1]

theorem shift_above (c : Clock x t d) (l : i < t+2) : 1 < orbit shortcut i (4*x) := by
  have p := c.pos
  match i with
  | 0 => rw [orbit]; omega
  | 1 => rw [orbit,shift_start,orbit]; omega
  | j+2 => rw [shift_two]; exact c.before (by omega)

theorem shift_four (c : Clock x t d) : orbit shortcut t (4*x) = 4 := by
  have w : orbit shortcut (t+2) (4*x) = 1 := by rw [shift_two,c.path.1]
  rw [shortcut_orbit_add] at w
  exact ends_four (shift_above c (by omega : t < t+2))
    (ends_even (y:=shortcut (orbit shortcut t (4*x))) w)

theorem passed_time (c : Clock x t d) : orbit shortcut i (4*x) ≤ 2 ↔ t < i := by
  constructor
  · intro h
    by_contra! l
    have a := shift_above c (show i < t+2 by omega)
    have b := shift_above c (show i+1 < t+2 by omega)
    rw [shortcut_orbit_add,show orbit shortcut i (4*x) = 2 by omega] at b
    exact (by decide : ¬1 < orbit shortcut 1 2) b
  intro h
  rcases (show t+1 ≤ i from h).eq_or_lt with e|e
  · rw [← e,shortcut_orbit_add,shift_four c]
    decide
  obtain ⟨k,rfl⟩ : ∃ k, i=k+2 := ⟨i-2,by omega⟩
  rw [shift_two]
  exact c.late (by omega)

theorem at_time (c : Clock x t d) : orbit shortcut i (4*x) = 4 ↔ t = i := by
  constructor
  · intro h
    have a : i ≤ t := le_of_not_gt (fun e => by
      have := (passed_time c).mpr e
      omega)
    have b : t < i+1 := (passed_time c).mp (by rw [shortcut_orbit_add,h]; decide)
    omega
  rintro rfl
  exact shift_four c

theorem passed_clock (c : Clock x t d) : marker x j ≤ 2 ↔ d < j := by
  rw [marker,passed_time c,← slot_time c,(slot_strict c.pos).lt_iff_lt]

theorem exact_clock (c : Clock x t d) : marker x j = 4 ↔ d = j := by
  rw [marker,at_time c,← slot_time c,(slot_strict c.pos).injective.eq_iff]

theorem miss_marker (p : 0 < x) (m : ¬ReachesOne step x) (j : ℕ) : 16384 ≤ marker x j := by
  have a : 16384 ≤ x := miss_large p m 0
  rw [marker]
  match slot x j with
  | 0 => rw [orbit]; omega
  | 1 => rw [orbit,shift_start,orbit]; omega
  | i+2 => rw [shift_two]; exact miss_large p m i

theorem exact_iff (p : 0 < x) : marker x j = 4 ↔ Clock x (slot x j) j := by
  constructor
  · intro h
    have r : ReachesOne step x := by
      by_contra m
      have := miss_marker p m j
      omega
    obtain ⟨t,d,c⟩ := exists_clock p r
    rw [← (exact_clock c).mp h,slot_time c]
    exact c
  intro c
  exact (exact_clock c).mpr rfl

theorem passed_iff (p : 0 < x) :
    marker x j ≤ 2 ↔ ∃ t d, Clock x t d ∧ d < j := by
  constructor
  · intro h
    have r : ReachesOne step x := by
      by_contra m
      have := miss_marker p m j
      omega
    obtain ⟨t,d,c⟩ := exists_clock p r
    exact ⟨t,d,c,(passed_clock c).mp h⟩
  rintro ⟨t,d,c,h⟩
  exact (passed_clock c).mpr h

theorem before_iff (p : 0 < x) :
    2 < marker x j ∧ marker x j ≠ 4 ↔ ∀ t d, Clock x t d → j < d := by
  by_cases r : ReachesOne step x
  · obtain ⟨t,d,c⟩ := exists_clock p r
    constructor
    · rintro ⟨l,h⟩ i u v
      have := (passed_clock v).not.mp l.not_ge
      have := (exact_clock v).not.mp h
      omega
    intro w
    have l := w _ _ c
    exact ⟨lt_of_not_ge ((passed_clock c).not.mpr l.not_gt),(exact_clock c).not.mpr l.ne'⟩
  have := miss_marker p r j
  exact ⟨fun _ t d v => (r ⟨_,v.first.2.1⟩).elim,fun _ => by omega⟩

theorem marker_iff : CollatzConjecture ↔ ∀ x : ℕ, 0 < x → ∃ j, marker x j = 4 := by
  constructor
  · intro h x p
    obtain ⟨t,d,c⟩ := exists_clock p (h x p)
    exact ⟨d,(exact_clock c).mpr rfl⟩
  intro h x p
  obtain ⟨j,e⟩ := h x p
  exact ⟨_,((exact_iff p).mp e).first.2.1⟩

theorem test_three : marker 3 0 = 3 ∧ marker 3 1 = 8 ∧ marker 3 2 = 4 ∧ marker 3 3 = 1 := by
  decide +kernel

end
end Query
end ConjectureLab.Collatz
