module

public import ConjectureLab.CollatzResidueWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Combining binary periods with the exclusion of multiples of three
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def edge (k : ℕ) := 6*2^k

def grade (x : ℕ) := Nat.log 2 (x/6)

def levy (x : ℕ) : ℝ :=
  if edge 18 ≤ x ∧ ¬3 ∣ x then fee (grade x - 1) x / ((x:ℝ)-2) else 0

theorem edge_mono : Monotone edge :=
  fun _ _ u => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)

theorem edge_succ (k : ℕ) : edge (k+1) = 12*2^k := by
  rw [edge,pow_succ]; omega

theorem grade_bound (l : 6 ≤ x) : edge (grade x) ≤ x ∧ x < edge (grade x+1) := by
  constructor
  · rw [edge,mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 6)]
    exact Nat.pow_log_le_self _ (by omega)
  rw [edge,mul_comm,← Nat.div_lt_iff_lt_mul (by decide : 0 < 6)]
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem grade_eq (a : edge k ≤ x) (b : x < edge (k+1)) : grade x = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact a
  rw [Nat.div_lt_iff_lt_mul (by decide),mul_comm]
  exact b

theorem levy_nonneg (x : ℕ) : 0 ≤ levy x := by
  rw [levy]
  split
  · rename_i u
    have b : (1572864:ℝ) ≤ x := by exact_mod_cast (show 1572864 ≤ x from u.1)
    exact div_nonneg (fee_nonneg _ _) (by linarith only [b])
  exact le_rfl

theorem levy_eq (h : 18 ≤ k) (l : 6 ≤ d) (u : d < 12) (w : a < 2^k) :
    levy (d*2^k+a) = weight (2^k) (d*2^k+a) * (fee (k-1) a / (2:ℝ)^k) := by
  have p : edge k ≤ d*2^k+a := (Nat.mul_le_mul_right (2^k) l).trans (Nat.le_add_right _ _)
  have q : d*2^k+a < edge (k+1) := by
    rw [edge_succ]
    have e := Nat.mul_le_mul_right (2^k) u
    rw [Nat.succ_mul] at e
    omega
  have e : fee (k-1) (d*2^k+a) = fee (k-1) a := by
    have f := fee_lift (k-1) a d
    rw [show k-1+1=k by omega,mul_comm (2^k)] at f
    exact f
  rw [levy,weight,grade_eq p q,e]
  have r := (edge_mono h).trans p
  by_cases g : 3 ∣ d*2^k+a
  · simp only [g,not_true_eq_false,and_false,ite_false,ite_true,zero_mul]
  rw [ite_eq_left ⟨r,g⟩,ite_eq_right g,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_mul_div_comm,mul_comm ((2:ℝ)^k),mul_div_mul_right _ _ (by positivity)]

theorem six_levies (h : 18 ≤ k) (w : a < 2^k) :
    levy (6*2^k+a) + levy (7*2^k+a) + levy (8*2^k+a) +
    (levy (9*2^k+a) + levy (10*2^k+a) + levy (11*2^k+a)) ≤
      (521/1000) * (fee (k-1) a / 2^k) := by
  have b : 262144 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have u : ¬3 ∣ 2^k := fun z =>
    (by decide : (3:ℕ)≠1) (((by decide : Nat.Coprime 3 2).pow_right k).eq_one_of_dvd z)
  rw [levy_eq h (d:=6) (by decide) (by decide) w,
    levy_eq h (d:=7) (by decide) (by decide) w,
    levy_eq h (d:=8) (by decide) (by decide) w,
    levy_eq h (d:=9) (by decide) (by decide) w,
    levy_eq h (d:=10) (by decide) (by decide) w,
    levy_eq h (d:=11) (by decide) (by decide) w]
  simpa only [add_mul] using mul_le_mul_of_nonneg_right (six_weights b u a)
    (div_nonneg (fee_nonneg (k-1) a) (by positivity : (0:ℝ) ≤ 2^k))

end
end ResidueBounds
end ConjectureLab.Collatz
