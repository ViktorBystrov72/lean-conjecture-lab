module

public import ConjectureLab.CollatzQueryEvaluate
import Mathlib.Tactic.Linarith

/-!
# Enough adjacent pairs for every one-odd fibre

The two starts 8q+4 and 8q+5 reach 3q+2 after three shortcuts with
one odd input. We therefore need a supply of intermediate points
congruent to two modulo three. A period of eighteen shortcuts adds
at least nine points. Only nine initial odd times need checking.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier

variable {k d y : ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem pair_seed : ∀ i : Fin 9, ∀ y : Fin 27, ¬3 ∣ y.val →
    i.val+1 ≤ countCell 1 2 (2*i.val+9) 2 y.val := by
  decide +kernel

theorem pair_stride (u : ¬3 ∣ y) (k : ℕ) :
    cell 1 2 k 2 y + k ≤ cell 1 2 (k+18) 2 y := by
  have e := discrepancy_period 1 2 k 2 y
  rw [show span 1 2 = 18 from rfl,discrepancy,discrepancy] at e
  have a := stride (d := 2) (h := 18) (by decide) k y
  have b : size 18 1 y = 9 := one_even u 9
  simp [change,sum_range_succ,b] at a
  omega

theorem pair_odd (u : ¬3 ∣ y) (i : ℕ) :
    i+1 ≤ cell 1 2 (2*i+9) 2 y := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < 9
    · rw [cell_mod,← countCell_eq]
      have z : ¬3 ∣ y%27 := fun v => u (((Nat.mod_modEq y 27).dvd_iff
        (by decide : 3 ∣ 27)).mp v)
      exact pair_seed ⟨i,h⟩ ⟨y%27,Nat.mod_lt _ (by decide)⟩ z
    have e := ih (i-9) (by omega)
    rw [show 2*i+9=2*(i-9)+9+18 by omega]
    exact le_trans (by omega) (pair_stride u _)

theorem pair_capacity (k y : ℕ) : size k 1 y ≤ cell 1 2 (k+8) 2 y := by
  by_cases v : 3 ∣ y
  · rw [multiple v]
    exact Nat.zero_le _
  have e := (one v k).2
  match k with
  | 0 => omega
  | i+1 =>
    by_cases h : i%2=0
    · rw [show i+1+8=2*(i/2)+9 by omega]
      exact le_trans (by omega) (pair_odd v (i/2))
    have w := pair_odd (show ¬3 ∣ 2*y by omega) (i/2)
    rw [show i+1+8=2*(i/2)+9+1 by omega,cell_step,show (1:ℕ)+1=2 from rfl]
    omega

theorem cell_capacity (k d y : ℕ) :
    size k (d+1) y ≤ cell 1 2 (k+8) (d+2) y := by
  induction k generalizing d y with
  | zero =>
    rw [zero_time]
    exact Nat.zero_le _
  | succ k ih =>
    cases d with
    | zero => exact pair_capacity _ _
    | succ d =>
      rw [show k.succ+8=k+8+1 by omega,expand,cell_step]
      apply Nat.add_le_add (ih _ _)
      split <;> first | exact ih _ _ | exact le_rfl

end ConjectureLab.Collatz.Census
