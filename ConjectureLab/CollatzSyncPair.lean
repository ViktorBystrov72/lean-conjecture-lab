module

public import ConjectureLab.CollatzSyncLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inverse square root bound for adjacent-pair failure on full binary blocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def pairConstant : ℝ := 16*(reserve+1)

theorem pair_pos : 1 ≤ pairConstant := by unfold pairConstant; linarith [reserve_pos]

theorem time_lower (t : ℕ) :
    ((t:ℝ)+1)*walk t edge live ≤ spent (t+1) edge live := by
  rw [spent_eq]
  have e := sum_le_sum (s := range (t+1)) (fun i h =>
    live_anti edge (show i ≤ t from Nat.le_of_lt_succ (mem_range.mp h)))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using e

theorem time_upper (t : ℕ) : spent t edge level ≤ (t:ℝ)*reserve := by
  rw [spent_eq]
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s := range t) (fun i _ => level_bound i)

theorem time_spent (t H : ℕ) :
    (H:ℝ)*spent t edge live ≤ H*(reserve+14*H*(reserve+1)) + t*reserve := by
  have b := (spent t edge).mono (cover_live H)
  rw [Mass.scale,Mass.plus,Mass.scale,Mass.plus,Mass.sum _ _ (fun i => here (i+1))] at b
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (uniform t) (low_bound t H)) (by positivity)) (time_upper t))

theorem pair_bound (h : H^2 ≤ t+1) : (H:ℝ)*avg t (atRisk t) ≤ pairConstant := by
  rw [edge_risk]
  have b := time_spent (t+1) H
  have l := mul_le_mul_of_nonneg_left (time_lower t) (Nat.cast_nonneg (α := ℝ) H)
  have g : (H:ℝ)^2 ≤ t+1 := by exact_mod_cast h
  have c : (H:ℝ) ≤ t+1 := by
    exact_mod_cast (show H ≤ t+1 by nlinarith)
  push_cast at b
  unfold pairConstant
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t:ℝ)+1)
  linarith only [l,b,g,mul_le_mul_of_nonneg_right c reserve_pos.le,
    mul_le_mul_of_nonneg_right g reserve_pos.le,Nat.cast_nonneg (α := ℝ) t]

end
end ConjectureLab.Collatz.Synchronization
