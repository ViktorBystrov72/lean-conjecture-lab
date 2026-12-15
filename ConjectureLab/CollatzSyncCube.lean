module

public import ConjectureLab.CollatzSyncPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A cubic moment for the lower bound at nonzero initial gap
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def cubic (P : Node) := level P ^ 3 - level P

theorem cubic_move (P : Node) : move cubic P ≤ cubic P + 3*level P := by
  unfold move cubic level
  by_cases b : P.mixed
  · rcases Nat.eq_zero_or_pos P.gap with h|h
    · rw [(start_gap b h).1,(start_gap b h).2,h]
      norm_num
    rcases two_gaps b h with ⟨u,v⟩|⟨u,v⟩ <;>
      rw [u,v,Nat.cast_sub (by omega : 1 ≤ P.gap)] <;> push_cast <;> apply le_of_eq <;> ring
  rw [(same_gap b).1,(same_gap b).2]
  have l : 0 ≤ (P.gap:ℝ) := by positivity
  linarith only [l]

theorem level_inc (P : Node) : Monotone (fun t => walk t P level) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [← walk_move]
  apply (walk t P).mono
  intro Q
  rw [level_move]
  exact le_add_of_nonneg_right (mark_nonneg _)

theorem cubic_bound (P : Node) (t : ℕ) :
    walk t P cubic ≤ cubic P + (3*t:ℝ)*walk t P level := by
  have e := flow P cubic t
  have q := (spent t P).mono (show ∀ Q, move cubic Q ≤ cubic Q + 3*level Q from
    fun Q => cubic_move Q)
  rw [Mass.plus,Mass.scale] at q
  have b : spent t P level ≤ (t:ℝ)*walk t P level := by
    rw [spent_eq]
    have a := sum_le_sum (s := range t) fun i h => level_inc P (mem_range.mp h).le
    simpa only [sum_const,card_range,nsmul_eq_mul] using a
  linarith only [e,q,b]

theorem third_moment (P : Node) (l : 0 < P.gap) (t : ℕ) :
    walk t P (fun Q => level Q ^ 3) ≤ (level P^2 + 3*t)*walk t P level := by
  have a : 1 ≤ level P := by unfold level; exact_mod_cast l
  have b : level P ≤ walk t P level := level_inc P (Nat.zero_le _)
  have c := cubic_bound P t
  unfold cubic at c
  rw [Mass.minus] at c
  linarith only [c,mul_le_mul_of_nonneg_left b (by nlinarith : 0 ≤ level P^2-1)]

end
end ConjectureLab.Collatz.Synchronization
