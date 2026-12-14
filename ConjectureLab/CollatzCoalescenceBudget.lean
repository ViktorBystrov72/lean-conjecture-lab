module

public import ConjectureLab.CollatzCoalescenceGap

/-!
# The remaining factor for each odd update
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

variable {a b x y d : ℕ}

def product : ℕ → ℕ
  | 0 => 1
  | n+1 => (1+3^n)*product n

theorem product_pos (n : ℕ) : 0 < product n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.add_pos_left (by decide) _) ih

def budget (d a b : ℕ) := 4^(d-max a b)*product (d-min a b)

theorem budget_comm (d a b : ℕ) : budget d a b = budget d b a := by
  rw [budget,budget,max_comm,min_comm]

theorem budget_pos (d a b : ℕ) : 0 < budget d a b :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (product_pos _)

theorem budget_up (l : a ≤ b) (u : b < d) :
    budget d a b = 4*budget d a (b+1) := by
  rw [budget,budget,max_eq_right l,min_eq_left l,max_eq_right (by omega : a ≤ b+1),
    min_eq_left (by omega : a ≤ b+1),show d-b=d-(b+1)+1 by omega,pow_succ',mul_assoc]

theorem budget_down (l : a < b) (u : b ≤ d) :
    budget d a b = (1+3^(d-(a+1)))*budget d (a+1) b := by
  rw [budget,budget,max_eq_right l.le,min_eq_left l.le,max_eq_right l,min_eq_left l,
    show d-a=d-(a+1)+1 by omega,product,mul_left_comm]

def cost (d a b x y : ℕ) := budget d a b * gap a b x y

theorem cost_comm (d a b x y : ℕ) : cost d a b x y = cost d b a y x := by
  rw [cost,cost,budget_comm,gap_comm]

theorem least (h : 0 < gap a b x y) (d : ℕ) : 1 ≤ cost d a b x y :=
  Nat.mul_pos (budget_pos _ _ _) h

theorem double_cost (d a b x y : ℕ) : cost d a b (2*x) (2*y) = 2*cost d a b x y := by
  rw [cost,cost,double_distance,mul_left_comm]

theorem right_cost (h : 0 < gap a b x y) (u : a ≤ d) (v : b < d) :
    cost d a (b+1) x (3*y+1) ≤ cost d a b x y := by
  unfold cost
  rcases le_or_gt a b with l|l
  · rw [budget_up l v,mul_assoc,mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (leading l h)
  rw [budget_comm d a b,budget_down l u,budget_comm d (b+1) a,mul_assoc,
    mul_left_comm (1+_),gap_comm a (b+1),gap_comm a b]
  rw [gap_comm] at h
  exact Nat.mul_le_mul_left _ (trailing l u h)

theorem left_cost (h : 0 < gap a b x y) (u : a < d) (v : b ≤ d) :
    cost d (a+1) b (3*x+1) y ≤ cost d a b x y := by
  rw [cost_comm,cost_comm d a b]
  rw [gap_comm] at h
  exact right_cost h v u

theorem both_cost_of_le (l : a ≤ b) (h : 0 < gap a b x y) (v : b < d) :
    cost d (a+1) (b+1) (3*x+1) (3*y+1) ≤ cost d a b x y := by
  have q : 0 < gap a (b+1) x (3*y+1) := by
    apply Nat.pos_of_ne_zero
    intro z
    have e := (gap_zero_le (by omega : a ≤ b+1) (by omega) z).1
    omega
  exact (left_cost q (by omega) v).trans (right_cost h (by omega) v)

theorem both_cost (h : 0 < gap a b x y) (u : a < d) (v : b < d) :
    cost d (a+1) (b+1) (3*x+1) (3*y+1) ≤ cost d a b x y := by
  rcases le_total a b with l|l
  · exact both_cost_of_le l h v
  rw [cost_comm,cost_comm d a b]
  rw [gap_comm] at h
  exact both_cost_of_le l h u

end ConjectureLab.Collatz.Coalescence
