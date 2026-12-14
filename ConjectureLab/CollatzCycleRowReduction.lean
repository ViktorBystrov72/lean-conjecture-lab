module

public import ConjectureLab.CollatzCycleRowMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite checks at the first tested depth

With a valid bound from depth 2^k onward at dyadic depths,
only smaller starts and short periods remain. At k = 14 the
earlier finite descent check would cover these starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def FiniteTest (k : ℕ) : Prop :=
  ∀ y < 2^k, 3*y < 2^k → y%2≠0 → 2 < y →
    ∀ p < 2^(k+1), 0 < p → orbit shortcut p y ≠ y

theorem check_of_reach (f : ∀ y : ℕ, 0 < y → 3*y < 2^k → ReachesOne step y) :
    FiniteTest k :=
  fun y _ l _ h p _ pp e => h.not_ge (known_only ⟨p,pp,e⟩ (f y (by omega) l))

theorem small_check : FiniteTest 14 := by
  apply check_of_reach
  intro y pos h
  apply Tally.small_reaches pos
  omega

theorem lap_reaches (h : Periods.Lap n p) (b : depth p (oddSteps p n) < 2^k)
    (f : FiniteTest k) : ReachesOne step n := by
  obtain ⟨x,m,l⟩ := small_vertex h
  obtain ⟨v,o⟩ := mem_filter.mp m
  have px := h.vertex_pos v
  have q := l.trans_lt b
  have le : p < 2^(k+1) := by
    rw [pow_succ]
    have := time_bound h
    have := depth_ge h.positive
    omega
  have z : x ≤ 2 := le_of_not_gt fun e =>
    f x (by omega) q o e p le h.long (loop_at h v).1
  obtain ⟨i,_,e⟩ := mem_image.mp v
  apply reachesOne_of_shortcut_meeting (n := n) (m := x) (k := i) (l := 0) e
  apply (reachesOne_iff_shortcut _).mpr
  rcases (by omega : x=1 ∨ x=2) with a|a
  · exact ⟨0,a⟩
  · exact ⟨1,by rw [a]; rfl⟩

theorem collatz_of_tests (t : Test k) (f : FiniteTest k) : CollatzConjecture := by
  intro n pos
  obtain ⟨i,r,pr,e⟩ := (repeated_iff_cycle n).mp (test_repeats t n pos)
  let y := orbit shortcut i n
  have py : 0 < y := shortcut_positive pos i
  obtain ⟨p,u,c⟩ := has_circuit (show y ∈ periodicPoints from ⟨r,pr,e⟩)
  have h := (first_iff_lap y p).mp ⟨py,c.pos,c.path.1,c.least⟩
  exact reachesOne_of_shortcut_meeting (n := n) (m := y) (k := i) (l := 0) rfl
    (lap_reaches h (depth_lt h t) f)

theorem test_iff (t : Test k) : CollatzConjecture ↔ FiniteTest k :=
  ⟨fun h => check_of_reach (fun y e _ => h y e),collatz_of_tests t⟩

theorem sufficient (t : Test 14) : CollatzConjecture :=
  collatz_of_tests t small_check

theorem obstruction (bad : ¬CollatzConjecture) :
    ∃ j ≥ 14, 1 ≤ score factor (2^j) := by
  by_contra! h
  exact bad (sufficient ⟨h⟩)

end
end CycleRows
end ConjectureLab.Collatz
