module

public import ConjectureLab.CollatzTernaryRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzIntervals

/-!
# The combined cost of common divisors in one band

If the odd states of disjoint cycles are all in [m,M], every unit
in the sum of gcd(p,u)-1 forces a distinct periodic vertex just
above 9 m. Count them by translated interval compression.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {n p m M x y : ℕ}

theorem Lap.target_window (h : Lap n p) (band : OddBand n p m M)
    (hx : x ∈ vertices n p) (hy : y ∈ vertices n p) (mark : Mark x y) :
    9*m+1 ≤ y ∧ y < 9*m+1+2*(M-9*m) := by
  have odd := mark.1
  have lo := (band _ hx odd).1
  have cap := h.top band hy
  rcases mark.nine with e | e | large
  · obtain ⟨a, ha, ta⟩ := h.parent hy
    have size := h.top band ha
    rw [shortcut] at ta
    split at ta <;> omega
  · have top := (band y hy (by omega)).2
    omega
  · omega

/-- The same bound holds for any finite family, including cycles with the
same readings. The positive parts and differences use natural subtraction. -/
theorem joint_gcd {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (band : ∀ i ∈ s, OddBand (n i) (p i) m M) :
    (∑ i ∈ s, (Nat.gcd (p i) (oddSteps (p i) (n i))-1))^20 ≤
      12^20 * (2*(M-9*m))^19 := by
  have witness (i : ι) : ∃ A : Finset ℕ, i ∈ s →
      A.card = Nat.gcd (p i) (oddSteps (p i) (n i))-1 ∧
      A ⊆ vertices (n i) (p i) ∧ ∀ y ∈ A, 9*m+1 ≤ y ∧ y < 9*m+1+2*(M-9*m) := by
    by_cases hi : i ∈ s
    · obtain ⟨A, cnt, marked⟩ := (laps i hi).distinct_targets
      refine ⟨A, fun _ => ⟨by omega, fun y hy => (marked y hy).1, ?_⟩⟩
      intro y hy
      obtain ⟨mem, x, hx, mark⟩ := marked y hy
      exact (laps i hi).target_window (band i hi) hx mem mark
    exact ⟨∅, fun h => (hi h).elim⟩
  choose A ha using witness
  have disj : (↑s : Set ι).PairwiseDisjoint A := by
    intro i hi j hj ne
    exact (sep hi hj ne).mono (ha i hi).2.1 (ha j hj).2.1
  have size : (s.biUnion A).card = ∑ i ∈ s, (Nat.gcd (p i) (oddSteps (p i) (n i))-1) := by
    rw [card_biUnion disj]
    exact sum_congr rfl fun i hi => (ha i hi).1
  have place (y : ℕ) (hy : y ∈ s.biUnion A) : 9*m+1 ≤ y ∧ y < 9*m+1+2*(M-9*m) := by
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hy
    exact (ha i hi).2.2 y mem
  rw [← size]
  by_cases pos : 0 < 2*(M-9*m)
  · apply Intervals.track_power periodic_track _ pos place
    intro y hy
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hy
    exact (laps i hi).sub ((ha i hi).2.1 mem)
  · have e := eq_empty_of_forall_notMem (s := s.biUnion A) fun y hy => by
      have := place y hy
      omega
    simp [e]

end Periods
end ConjectureLab.Collatz
