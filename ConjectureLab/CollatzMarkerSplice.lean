module

public import ConjectureLab.CollatzMarkerLap
public import ConjectureLab.CollatzMarkerReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The true segment and the final deletions

Write the vertices explicitly, with no periodic continuation needed
past the closing time. Every state through the odd endpoint belongs to
the given trajectory. All further edges drop one binary digit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n p u x k l y i j B : ℕ}

def track (x k i : ℕ) : ℕ :=
  if i < k then orbit shortcut i x else orbit shortcut k x / 2^(i-k)

theorem track_first (x k : ℕ) (le : i ≤ k) : track x k i = orbit shortcut i x := by
  rcases lt_or_eq_of_le le with lt | rfl
  · exact ite_eq_left lt
  · simp [track]

theorem track_last (x k j : ℕ) :
    track x k (k+j) = orbit shortcut k x / 2^j := by simp [track]

theorem track_early (x k : ℕ) (lt : i < k) :
    track x k (i+1) = shortcut (track x k i) := by
  rw [track_first _ _ lt,track_first _ _ lt.le,Nat.succ_eq_add_one,shortcut_orbit_add]
  rfl

theorem track_late (x k : ℕ) (le : k ≤ i) :
    track x k (i+1) = track x k i / 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_assoc,track_last,track_last,pow_succ,Nat.div_div_eq_div_mul]

theorem track_steps (x k i : ℕ) : Allowed (track x k i) (track x k (i+1)) := by
  rcases lt_or_ge i k with lt | ge
  · rw [track_early _ _ lt]
    exact shortcut_allowed _
  · exact .inl (track_late _ _ ge)

theorem true_rise (x : ℕ) : rise x (shortcut x) = oddSteps 1 x := by
  unfold rise
  simp only [oddSteps,shortcut,Nat.zero_add]
  split_ifs <;> omega

theorem track_weight (x k i : ℕ) : weight (track x k) i = oddSteps (min i k) x := by
  induction i with
  | zero => simp [weight,oddSteps]
  | succ i ih =>
    rw [weight_next,ih]
    rcases lt_or_ge i k with lt | ge
    · rw [min_eq_left lt.le,min_eq_left lt,oddSteps_add,track_early _ _ lt,
        true_rise,track_first _ _ lt.le]
    · rw [min_eq_right ge,min_eq_right (by omega),track_late _ _ ge]
      simp [rise]

theorem Return.lap (a : Return p u x k l y) : Lap (track x k) p u where
  edge i _ := track_steps _ _ _
  loop := by
    rw [← a.length,track_last,a.segment.1,a.head,track_first _ _ (Nat.zero_le _)]
    rfl
  total := by
    rw [track_weight,min_eq_right (by have := a.length; omega),a.segment.2]

theorem Return.simple (a : Return p u x k l y) (r : Record p u) : Simple (track x k) p :=
  a.lap.simple r

theorem Return.departs (a : Return p u x k l y) :
    track x k (k+1) ≠ shortcut (track x k k) := by
  rw [track_late _ _ le_rfl,track_first _ _ le_rfl,a.segment.1]
  exact a.exception

theorem track_bound (bound : ∀ j, orbit shortcut j n ≤ B) (t k i : ℕ) :
    track (orbit shortcut t n) k i ≤ B := by
  unfold track
  split
  · rw [← shortcut_orbit_add]; exact bound _
  · rw [← shortcut_orbit_add]; exact (Nat.div_le_self _ _).trans (bound _)

theorem Return.large (a : Return p u x k l y) (high : ∀ i, B ≤ orbit shortcut i x)
    (i : ℕ) (hi : i ≤ p) : B ≤ track x k i := by
  rcases lt_or_ge i k with lt | ge
  · rw [track_first x k lt.le]; exact high i
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [track_last,a.segment.1]
    have b : B ≤ x := high 0
    refine b.trans ?_
    rw [← a.head]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by have := a.length; omega))
      (Nat.two_pow_pos _)


end
end Markers
end ConjectureLab.Collatz
