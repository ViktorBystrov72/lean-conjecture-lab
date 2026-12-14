module

public import ConjectureLab.CollatzMinimumFrequency
public import ConjectureLab.CollatzSmoothPrefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lower approximations for the frequency estimate

A power of three with a prescribed quotient by a smooth number
supplies an arbitrarily small positive tolerance.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem lower_power {k : ℕ} (pk : 0 < k) : ∃ a b : ℕ, 0 < b ∧ 2^a ≤ 3^b ∧
    2^k * 3^b < (2^k+1)*2^a := by
  obtain ⟨B,h⟩ := Choices.smooth_prefix (2^k) (Nat.two_pow_pos _)
  obtain ⟨i,u,e⟩ := h (3^(B+1)) (by
    exact (Nat.le_succ _).trans (Nat.lt_pow_self (by decide)).le)
  have lo : 2^k*(2^i*3^u) ≤ 3^(B+1) := by rw [← e]; exact Nat.div_mul_le_self _ _
  have hi := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^i*3^u)).mp
    (e.trans_lt (Nat.lt_succ_self _))
  rw [← mul_assoc,← pow_add] at lo
  have t : u ≤ B+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans lo)
  let b := B+1-u
  rw [show 3^(B+1) = 3^b * 3^u by rw [← pow_add,Nat.sub_add_cancel t]] at lo hi
  rw [← mul_assoc] at hi
  have l := Nat.le_of_mul_le_mul_right lo (by positivity)
  have g := Nat.lt_of_mul_lt_mul_right hi
  by_cases pb : b = 0
  · rw [pb,pow_zero] at l
    have z : k+i = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using l)
    omega
  refine ⟨k+i,b,Nat.pos_of_ne_zero pb,l,?_⟩
  rw [pow_add,mul_left_comm (2^k+1)]
  exact Nat.mul_lt_mul_of_pos_left g (Nat.two_pow_pos _)

theorem lower_drift (h : 0 < ε) : ∃ a b : ℕ, 0 < b ∧ 2^a ≤ 3^b ∧
    b * log 3 - a * log 2 < ε := by
  obtain ⟨j,p⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1:ℝ)<2)
  obtain ⟨a,b,pb,l,g⟩ := lower_power (Nat.succ_pos j)
  refine ⟨a,b,pb,l,?_⟩
  have q : (2:ℝ)^(j+1)*3^b < (2^(j+1)+1)*2^a := by exact_mod_cast g
  have t : (3:ℝ)^b / 2^a < 1+1/2^(j+1) := by
    rw [div_lt_iff₀ (by positivity),add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity)]
    linarith only [q]
  have w := log_le_sub_one_of_pos (by positivity : 0 < (3:ℝ)^b/2^a)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at w
  have u : (1:ℝ)/2^(j+1) < ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ h]
    exact p.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  linarith only [w,t,u]

end
end Minima
end ConjectureLab.Collatz
