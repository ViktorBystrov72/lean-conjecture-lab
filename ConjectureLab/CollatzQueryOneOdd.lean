module

public import ConjectureLab.CollatzQueryPrefix
import Mathlib.Tactic.Positivity

/-!
# One remaining odd input

In each complete interval of 2*3^n times the cell count increases by
one. At earlier times no cell can contain more than one source.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Frontier Partners

variable {y n k d a b s : ℕ}

theorem cell_pad (a n k d y t : ℕ) :
    cell n a k d y ≤ cell n (2^t*a) (t+k) d y := by
  unfold cell
  apply card_le_card_of_injOn (fun x => 2^t*x)
  · intro x h
    obtain ⟨g,l⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem.mpr ((mem.mp g).pad t),
      (show x ≡ a [MOD 3^n] from l).mul_left _⟩
  exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t) e

theorem one_even (u : ¬3 ∣ y) (j : ℕ) : size (2*j) 1 y = j := by
  have h := one u (2*j)
  omega

theorem one_period_cell (u : ¬3 ∣ y) (n a : ℕ) : cell n a (period n) 1 y = 1 := by
  have t : span n 1 ∣ period n := by simp [span]
  have e := equal_cells (by decide : 0 < 1) t a y
  rw [period,one_even u] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^n) (e.trans (mul_one _).symm)

theorem one_cell_le (u : ¬3 ∣ y) (l : k ≤ period n) (a : ℕ) :
    cell n a k 1 y ≤ 1 := by
  have e := cell_pad a n k 1 y (period n-k)
  rwa [Nat.sub_add_cancel l,one_period_cell u] at e

theorem one_cell_step (u : ¬3 ∣ y) (n a k : ℕ) :
    cell n a (k+period n) 1 y = cell n a k 1 y + 1 := by
  have h := discrepancy_period n a k 1 y
  have g := stride (d := 1) (h := period n)
    (by simp [period]) k y
  simp [change,period,one_even u] at g
  rw [discrepancy,discrepancy,span,Nat.add_sub_cancel,period,g] at h
  push_cast at h
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^n)
  rw [period,mul_add,mul_one]
  exact_mod_cast (show (3:ℤ)^n * cell n a (k+2*3^n) 1 y =
    3^n * (cell n a k 1 y:ℤ) + 3^n by linarith only [h])

theorem one_cell (u : ¬3 ∣ y) (n a k : ℕ) :
    cell n a k 1 y = k/period n + cell n a (k%period n) 1 y := by
  have g (q r : ℕ) : cell n a (r+period n*q) 1 y = q + cell n a r 1 y := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,← add_assoc,one_cell_step u,ih]
      omega
  conv_lhs => rw [← Nat.mod_add_div k (period n)]
  exact g _ _

theorem one_cell_bounds (u : ¬3 ∣ y) (n a k : ℕ) :
    k/period n ≤ cell n a k 1 y ∧ cell n a k 1 y ≤ k/period n + 1 := by
  rw [one_cell u]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
    (one_cell_le u (Nat.mod_lt k (period_pos n)).le a) _⟩

end ConjectureLab.Collatz.Census
