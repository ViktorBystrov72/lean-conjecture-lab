module

public import ConjectureLab.CollatzSyncGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting crossings of each level over a finite horizon
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def current (j : ℕ) (P : Node) := (if j=0 then (2:ℝ) else 1)*active j P

private theorem crossing_pos (g j : ℕ) (h : 0 < g) :
    (mark (j<g+1) + mark (j<g-1))/2 =
      mark (j<g) + ((if j=0 then (2:ℝ) else 1)*mark (g=j) - mark (g=j+1))/2 := by
  unfold mark
  split_ifs <;> first | omega | norm_num

theorem crossing (j : ℕ) (P : Node) :
    move (above j) P = above j P + (1/2)*(current j P - current (j+1) P) := by
  simp only [move,above,current,active,Nat.succ_ne_zero,ite_false,one_mul,one_div,inv_mul_eq_div]
  by_cases b : P.mixed
  · simp only [b,and_true]
    rcases Nat.eq_zero_or_pos P.gap with h|h
    · rw [(start_gap b h).1,(start_gap b h).2,h]
      unfold mark
      split_ifs <;> first | contradiction | omega | norm_num
    rcases two_gaps b h with ⟨u,v⟩|⟨u,v⟩
    · rw [u,v]; exact crossing_pos _ _ h
    rw [u,v,add_comm (mark _)]
    exact crossing_pos _ _ h
  simp only [b,and_false,no (id : ¬False),(same_gap b).1,(same_gap b).2]
  ring

theorem current_anti (t : ℕ) : Antitone (fun j => spent t edge (current j)) := by
  apply antitone_nat_of_succ_le
  intro j
  have h := flow edge (above j) t
  have e := funext (crossing j)
  have z : above j edge = 0 := no (Nat.not_lt_zero _)
  rw [e,Mass.plus,Mass.scale,Mass.minus,z] at h
  linarith only [h,(walk t edge).nonneg (show ∀ P, 0 ≤ above j P from fun _ => mark_nonneg _)]

theorem active_bound (t j : ℕ) :
    spent t edge (active j) ≤ 2*spent t edge (active 0) := by
  have e : current 0 = fun P => 2*active 0 P := rfl
  have l := current_anti t (Nat.zero_le j)
  dsimp only at l
  rw [e,Mass.scale] at l
  refine le_trans ((spent t edge).mono ?_) l
  intro P
  unfold current
  split
  · have g : 0 ≤ active j P := mark_nonneg _
    linarith
  rw [one_mul]

end
end ConjectureLab.Collatz.Synchronization
