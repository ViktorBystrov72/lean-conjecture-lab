module

public import ConjectureLab.CollatzLeftLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Paired counts on ordinary Collatz trajectories

Only the shortcut clock is used to locate the digits. On a positive
trajectory missing one, all the height conditions hold automatically.
An arbitrary number of wraps can be read as one prefix count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

open Transitions

variable {n t : ℕ}

theorem orbit_count (pn : 0 < n) (miss : ¬ReachesOne step n) (t : ℕ) :
    leftHeight (orbit shortcut t n) + 12*t =
      leftHeight n + 19*oddSteps t n + signals (Tally.path n) t := by
  have e := eleven (X := Tally.path n) (p := t) (fun i _ => Tally.path_step _ i)
    (fun i _ => le_trans (by decide : 1225 ≤ 8192) (Tally.high_miss pn miss _))
  rw [Tally.path_weight] at e
  exact e

theorem cycle_counts (pn : 0 < n) (miss : ¬ReachesOne step n) (back : orbit shortcut p n=n) :
    p=19*Tally.visits (Tally.path n) p + 27*signals (Tally.path n) p ∧
    oddSteps p n=12*Tally.visits (Tally.path n) p + 17*signals (Tally.path n) p := by
  have f := orbit_count pn miss p
  rw [back] at f
  have g := Tally.cycle_count pn miss back
  constructor <;> omega

theorem orbit_safe (pn : 0 < n) (miss : ¬ReachesOne step n) (i t : ℕ) :
    Admissible (Tally.path (orbit shortcut i n)) t := by
  refine ⟨fun j _ => Tally.path_step _ j,fun j _ => ?_⟩
  rw [Tally.path,← shortcut_orbit_add]
  exact .inl ((miss_live pn miss _).extend (by decide))

theorem every_84 (pn : 0 < n) (miss : ¬ReachesOne step n) (i : ℕ) :
    ∃ j < 84, Signal (orbit shortcut (i+j) n) := by
  have g := orbit_safe pn miss i 84
  obtain ⟨j,l,r⟩ := cover_84 g.1 g.2
  exact ⟨j,l,by rw [shortcut_orbit_add]; exact r⟩

theorem orbit_block (pn : 0 < n) (miss : ¬ReachesOne step n) (i : ℕ) (f : Check t k) :
    k < signals (Tally.path (orbit shortcut i n)) t := by
  have g := orbit_safe pn miss i t
  exact longer f g.1 g.2

theorem add_signals (n t i : ℕ) : signals (Tally.path n) (t+i) =
    signals (Tally.path n) t + signals (Tally.path (orbit shortcut t n)) i := by
  rw [← signal_count,← signal_count,← signal_count,total,total,total,sum_range_add]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  rw [Tally.path,shortcut_orbit_add]
  rfl

theorem one_wrap (f : ReturnRotation.Marked x) :
    signals (Tally.path x) (Tally.jumpTime x) = ReturnRotation.bitAt x := by
  obtain ⟨i,j,a,b,g⟩ := f.segment
  rw [carry_eq g,ReturnRotation.bitAt,
    Itinerary.symbol_eq (List.get_mem Tally.words i) (show x/3^a=word i from g.first),
    Itinerary.symbol_eq (List.get_mem Tally.words j) (show Tally.nextVisit x/3^b=word j from g.last)]
  rfl

theorem all_wraps (f : ReturnRotation.Marked x) (n : ℕ) :
    signals (Tally.path x) (ReturnRotation.ticks n x) = ReturnRotation.wraps n x := by
  induction n generalizing x with
  | zero => simp [ReturnRotation.ticks,ReturnRotation.wraps,signals]
  | succ n ih =>
    rw [ReturnRotation.ticks,ReturnRotation.wraps,add_signals,one_wrap f,← ih f.next]
    rfl

end
end CutPairs
end ConjectureLab.Collatz
