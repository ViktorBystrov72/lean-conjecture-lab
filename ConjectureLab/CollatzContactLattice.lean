module

public import ConjectureLab.CollatzContactModulus
public import ConjectureLab.CollatzDescentStopping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Spacing of the integer reciprocals of the admissible slopes
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- A normalized reciprocal slope at odd budget B. -/
def index (B s i : ℕ) := 2^s*3^(B-i)

theorem index_eq (h : i ≤ B) : index B s i * 3^i = 2^s*3^B := by
  rw [index,mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem index_pos (B s i : ℕ) : 0 < index B s i := by unfold index; positivity

theorem gap_small (h : 3^i < 2^s) : i + 3*3^i < 3*2^s := by
  have l := Descent.cap_lt h
  rw [Markers.cap,Markers.gap,Nat.div_lt_iff_lt_mul (by omega)] at l
  rw [mul_comm (2^s)] at l
  have a := Nat.lt_of_mul_lt_mul_right l
  omega

theorem gap_scaled (h : 3^i < 2^s) (u : j ≤ t) (v : 0 < i) :
    j+i + 3*(2^t*3^i) < 3*(2^t*2^s) := by
  have a := Nat.mul_lt_mul_of_pos_left (gap_small h) (Nat.two_pow_pos t)
  have b : j+i ≤ 2^t*i := by
    have e := Nat.mul_le_mul_right i (show t+1 ≤ 2^t from Nat.lt_two_pow_self)
    have l := Nat.le_mul_of_pos_right t v
    rw [add_mul,one_mul] at e
    omega
  linarith only [a,b]

theorem gap_extend (p : i+3*j < 3*k) (r : 0 < m) : i + 3*(j*m) < 3*(k*m) := by
  have a := Nat.mul_lt_mul_of_pos_right p r
  linarith only [a,Nat.le_mul_of_pos_right i r]

theorem index_gap (a : i ≤ s) (b : j ≤ t) (c : i ≤ B) (d : j ≤ B)
    (h : index B t j < index B s i) :
    i + 3*index B t j < 3*index B s i := by
  unfold index at h ⊢
  have u := a.trans_lt Nat.lt_two_pow_self
  rcases le_or_gt s t with l|l
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add,mul_assoc] at h ⊢
    have e := Nat.lt_of_mul_lt_mul_left h
    have z := Nat.mul_le_mul_left (2^s) (show 2^r*3^(B-j)+1 ≤ 3^(B-i) from e)
    rw [mul_add,mul_one] at z
    omega
  rcases le_or_gt i j with g|g
  · have f : 2*(2^t*3^(B-j)) ≤ 2^s*3^(B-i) := by
      rw [← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have z := Nat.le_mul_of_pos_right (2^s) (show 0 < 3^(B-i) by positivity)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l.le
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le g.le
  rw [show B-j = e+(B-(j+e)) by omega,pow_add (3:ℕ),← mul_assoc (2^t) (3^e),pow_add (2:ℕ)] at h ⊢
  exact gap_extend (m := 3^(B-(j+e))) (gap_scaled (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h))
    b (by omega)) (by positivity)

theorem index_mul (a : i ≤ B) : (index B s i:ℝ) * gain s i = 3^B := by
  rw [gain,← mul_div_assoc,div_eq_iff (by positivity),mul_comm ((3:ℝ)^B)]
  exact_mod_cast index_eq a

theorem gain_iff (a : i ≤ B) (b : j ≤ B) :
    gain s i < gain t j ↔ index B t j < index B s i := by
  have p : (0:ℝ) < index B s i := by exact_mod_cast index_pos _ _ _
  rw [← mul_lt_mul_iff_right₀ p,index_mul a,← index_mul (s := t) b,
    mul_lt_mul_iff_left₀ (gain_pos _ _)]
  exact_mod_cast Iff.rfl

end
end Contacts
end ConjectureLab.Collatz
