module

public import ConjectureLab.CollatzCoalescenceDeadline
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Separation bounds for unequal odd budgets
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

variable {a b d m x y t : ℕ}

theorem product_mono : Monotone product := by
  apply monotone_nat_of_le_succ
  intro n
  rw [product]
  exact Nat.le_mul_of_pos_left _ (Nat.add_pos_left (by decide) _)

theorem product_upper (m : ℕ) : product m ≤ 2^(m*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have e : 1+3^m ≤ 2^(2*m+1) := by
      rw [pow_succ',pow_mul]
      have := Nat.pow_le_pow_left (show 3 ≤ (2:ℕ)^2 by decide) m
      have := Nat.one_le_pow m 3 (by decide)
      omega
    rw [product,show (m+1)*(m+1)=2*m+1+m*m by ring,pow_add]
    exact Nat.mul_le_mul e ih

theorem horizon_bound (d : ℕ) : horizon d ≤ (d+1)^2 := by
  have e : bound d ≤ 2^(2*d+d*d) := by
    rw [bound,pow_add,pow_mul]
    exact Nat.mul_le_mul_left _ (product_upper _)
  have b : 0 < bound d := Nat.mul_pos (Nat.pow_pos (by decide)) (product_pos _)
  unfold horizon
  have l := (Nat.le_log_iff_pow_le (by decide : 1 < 2) b.ne').mp
    (show Nat.log 2 (bound d) ≤ _ from le_rfl)
  have r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (l.trans e)
  rw [show (d+1)^2=2*d+d*d+1 by ring]
  omega

theorem product_part (d m : ℕ) :
    product d ≤ product (d-m) * (3^d)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases l : m < d
    · have u : 1+3^(d-(m+1)) ≤ 3^d := by
        have a := Nat.pow_le_pow_right (by decide : 0 < 3)
          (show d-(m+1)+1 ≤ d by omega)
        rw [pow_succ'] at a
        have h := Nat.pow_pos (n:=d-(m+1)) (show 0 < 3 by decide)
        omega
      rw [show d-m=d-(m+1)+1 by omega,product] at ih
      rw [pow_succ',← mul_assoc,mul_comm (product _)]
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u))
    rw [Nat.sub_eq_zero_of_le (by omega : d ≤ m)] at ih
    rw [Nat.sub_eq_zero_of_le (by omega : d ≤ m+1)]
    exact ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity)
      (Nat.le_succ m)))

theorem spend_both (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d)
    (l : min (oddSteps t x) (oddSteps t y) ≤ m) (h : ¬Meet t x y) :
    2^t * product (d-m) ≤ 4^d * product d * Nat.dist x y := by
  have p : product (d-m) ≤ state d t x y := by
    unfold state cost budget
    exact (product_mono (Nat.sub_le_sub_left l d)).trans
      ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans
        (Nat.le_mul_of_pos_right _ (separated h)))
  exact (Nat.mul_le_mul_left _ p).trans (state_bound u v h)

theorem imbalance (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d)
    (l : min (oddSteps t x) (oddSteps t y) ≤ m) (h : ¬Meet t x y) :
    2^t ≤ 4^d * 3^(d*m) * Nat.dist x y := by
  apply Nat.le_of_mul_le_mul_right _ (product_pos (d-m))
  refine (spend_both u v l h).trans ?_
  rw [pow_mul,mul_right_comm _ (Nat.dist _ _),mul_assoc (4^d) ((3^d)^m),
    mul_comm ((3^d)^m)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (product_part d m))

theorem width_bound (u : oddSteps t x ≤ d) (v : oddSteps t (x+1) ≤ d)
    (l : min (oddSteps t x) (oddSteps t (x+1)) ≤ m) (h : ¬Meet t x (x+1)) :
    t ≤ 2*d*(m+1) := by
  have e := imbalance u v l h
  rw [show Nat.dist x (x+1) = 1 by simp [Nat.dist],mul_one] at e
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [show 2*d*(m+1)=2*(d+d*m) by ring,pow_mul,pow_add]
  exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) _))

end ConjectureLab.Collatz.Coalescence
