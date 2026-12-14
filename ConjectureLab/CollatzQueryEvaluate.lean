module

public import ConjectureLab.CollatzQueryCopies

/-!
# Evaluating one residue class by the inverse recurrence

The recursion stops as soon as the odd count becomes zero. It never
enumerates all starts in the interval used to define the fibre.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset

variable {n a k d y : ℕ}

theorem cell_step (n a k d y : ℕ) :
    cell n a (k+1) (d+1) y = cell n a k (d+1) (2*y) +
      if y%3=2 then cell n a k d (parent y) else 0 := by
  have e := tally_step (indicator n a) k d y
  simp only [tally_indicator] at e
  split_ifs at e ⊢ <;> exact_mod_cast e

theorem cell_no_odds (n a k y : ℕ) :
    cell n a k 0 y = if (2^k*y)%3^n = a%3^n then 1 else 0 := by
  have e := tally_no_odds (indicator n a) k y
  rw [tally_indicator,indicator] at e
  split_ifs at e ⊢ <;> exact_mod_cast e

theorem cell_mod (n a k d y : ℕ) :
    cell n a k d y = cell n a k d (y%3^(n+d)) := by
  have h (q z : ℕ) : cell n a k d (3^(n+d)*q+z) = cell n a k d z := by
    apply Int.ofNat_inj.mp
    rw [← tally_indicator,← tally_indicator,add_comm n d,pow_add,mul_assoc,tally_shift,tally]
    exact sum_congr rfl fun x _ => by
      rw [indicator,indicator,mul_left_comm,Nat.mul_add_mod]
  conv_lhs => rw [← Nat.div_add_mod y (3^(n+d))]
  exact h _ _

def countCell (n a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | k, 0, y => if (2^k*y)%3^n = a%3^n then 1 else 0
  | 0, _+1, _ => 0
  | k+1, d+1, y => countCell n a k (d+1) (2*y) +
      if y%3=2 then countCell n a k d (parent y) else 0

theorem countCell_eq (n a k d y : ℕ) : countCell n a k d y = cell n a k d y := by
  induction k generalizing d y with
  | zero =>
    cases d with
    | zero => rw [countCell,cell_no_odds]
    | succ d => rw [countCell,cell_empty (zero_time _ _)]
  | succ k ih =>
    cases d with
    | zero => rw [countCell,cell_no_odds]
    | succ d => rw [countCell,cell_step,ih,ih]

end ConjectureLab.Collatz.Census
