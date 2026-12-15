module

public import ConjectureLab.CollatzSyncReturns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric moves of the difference in the two counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def level (P : Node) : ℝ := P.gap
def active (j : ℕ) (P : Node) := mark (P.gap = j ∧ P.mixed)
def here (j : ℕ) (P : Node) := mark (P.gap = j)
def above (j : ℕ) (P : Node) := mark (j < P.gap)

theorem same_gap {P : Node} (b : ¬P.mixed) :
    (P.child 0).gap=P.gap ∧ (P.child 1).gap=P.gap := by
  rw [child_gap,child_gap,tick_zero,tick_zero]
  have e : tick P.x=tick P.y := not_ne_iff.mp b
  have := tick_one P.x P.a
  have := tick_one P.y (P.a+P.gap)
  omega

theorem start_gap {P : Node} (b : P.mixed) (h : P.gap = 0) :
    (P.child 0).gap=1 ∧ (P.child 1).gap=1 := by
  rw [child_gap,child_gap,tick_zero,tick_zero]
  have e : tick P.x ≠ tick P.y := b
  have := tick_one P.x P.a
  have := tick_one P.y (P.a+P.gap)
  omega

theorem two_gaps {P : Node} (b : P.mixed) (h : 0 < P.gap) :
    ((P.child 0).gap=P.gap+1 ∧ (P.child 1).gap=P.gap-1) ∨
    ((P.child 1).gap=P.gap+1 ∧ (P.child 0).gap=P.gap-1) := by
  rw [child_gap,child_gap,tick_zero,tick_zero]
  have e : tick P.x ≠ tick P.y := b
  have := tick_one P.x P.a
  have := tick_one P.y (P.a+P.gap)
  omega

theorem level_move (P : Node) : move level P = level P + active 0 P := by
  unfold move level active
  by_cases b : P.mixed
  · rcases Nat.eq_zero_or_pos P.gap with h|h
    · rw [(start_gap b h).1,(start_gap b h).2,yes ⟨h,b⟩,h]
      norm_num
    rw [no (by omega : ¬(P.gap=0 ∧ P.mixed))]
    rcases two_gaps b h with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [u,v,Nat.cast_sub (by omega : 1 ≤ P.gap)] <;> push_cast <;> ring
  rw [(same_gap b).1,(same_gap b).2,no (fun e => b e.2)]
  ring

theorem level_eq (P : Node) (t : ℕ) :
    walk t P level = level P + spent t P (active 0) := by
  have e : move level = fun Q => level Q + active 0 Q := funext level_move
  have h := flow P level t
  rw [e,Mass.plus] at h
  linarith only [h]

end
end ConjectureLab.Collatz.Synchronization
