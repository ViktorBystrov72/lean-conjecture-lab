module

public import ConjectureLab.CollatzSyncBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integrated linear bound through any finite set of low levels
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

theorem delay_sum (t H : ℕ) :
    (∑ i ∈ range H, spent t edge (here (i+1))) ≤
      4*(Fusion.cost H:ℝ)*(reserve+1) := by
  induction H with
  | zero => simp [Fusion.cost]
  | succ H ih =>
    have e := occupation (Nat.succ_pos H) t
    have g := (home_time t).trans (uniform t)
    have w := mul_le_mul_of_nonneg_left (add_le_add_left g 1)
      (by positivity : 0 ≤ 4*((Fusion.delay (H+1):ℝ)+1))
    rw [sum_range_succ,Fusion.cost]
    push_cast
    linarith only [e,w,ih]

theorem low_bound (t H : ℕ) :
    (∑ i ∈ range H, spent t edge (here (i+1))) ≤ 14*(H:ℝ)*(reserve+1) := by
  refine (delay_sum _ _).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [reserve_pos]))
  exact_mod_cast (show 4*Fusion.cost H ≤ 14*H by have := Fusion.cost_le H; omega)

theorem cover_live (H : ℕ) (P : Node) :
    (H:ℝ)*live P ≤ (H:ℝ)*(home P+(∑ i ∈ range H, here (i+1) P)) + level P := by
  have h (i : ℕ) (_ : i ∈ range H) : 0 ≤ here (i+1) P := mark_nonneg _
  have b := sum_nonneg h
  have l : 0 ≤ level P := by unfold level; positivity
  rcases Nat.eq_zero_or_pos P.gap with e|e
  · rw [home_live e]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right b)
      (by positivity)) l
  rcases le_or_gt P.gap H with g|g
  · obtain ⟨i,r⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    have q := single_le_sum h (mem_range.mpr (show i<H by omega))
    rw [here,yes r] at q
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (((live_le P).trans q).trans (le_add_of_nonneg_left (home_nonneg _))) (by positivity)) l
  have a := mul_le_mul_of_nonneg_left (live_le P) (Nat.cast_nonneg (α := ℝ) H)
  rw [mul_one] at a
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (add_nonneg (home_nonneg _) b))
    (a.trans (by unfold level; exact_mod_cast g.le))

end
end ConjectureLab.Collatz.Synchronization
