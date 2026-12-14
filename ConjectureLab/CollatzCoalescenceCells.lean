module

public import ConjectureLab.CollatzCoalescenceVisits

/-!
# A target-independent bound for the error in one ternary cell
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census Frontier

variable {k d y : ℕ}

/-- Scaling by the number of cells introduces at most one cell width of error. -/
theorem cell_one (n a k y : ℕ) :
    Nat.dist (3^n * cell n a k 1 y) (size k 1 y) ≤ 3^n := by
  by_cases u : 3 ∣ y
  · have z := multiple u k 0
    simp [cell_empty z n a,z,Nat.dist]
  obtain ⟨l,r⟩ := one_cell_bounds u n a k
  have h := Nat.mul_le_mul_left (3^n) l
  have g := Nat.mul_le_mul_left (3^n) r
  rw [mul_add,mul_one] at g
  have b := one u k
  have s := Nat.mod_lt k (period_pos n)
  have e := Nat.div_add_mod k (period n)
  rw [period,mul_assoc] at e
  rw [period] at s l r h g
  unfold Nat.dist
  omega

/-- At every positive weight the count at the preceding weight bounds the error. -/
theorem cell_error (n a k d y : ℕ) :
    Nat.dist (3^n * cell n a k (d+1) y) (size k (d+1) y) ≤ 3^n * size k d y := by
  induction k generalizing d y with
  | zero =>
    simp [cell_empty (zero_time d y) n a,zero_time,Nat.dist]
  | succ k ih =>
    cases d with
    | zero => simpa only [zero_odd,mul_one] using cell_one n a (k+1) y
    | succ d =>
      rw [cell_step,expand,expand]
      split_ifs
      · have u := ih (d+1) (2*y)
        have v := ih d (parent y)
        rw [mul_add,mul_add]
        unfold Nat.dist at *
        omega
      simpa only [add_zero] using ih (d+1) (2*y)

end ConjectureLab.Collatz.Coalescence
