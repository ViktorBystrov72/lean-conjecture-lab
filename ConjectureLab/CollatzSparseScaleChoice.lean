module

public import ConjectureLab.CollatzSparseScaleInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Choosing the block count by integer arithmetic

The dyadic choice is within a factor of two of a ninth root. The
binomial comparison keeps the leading exponent cost bounded even
at the two ends of that factor-of-two interval.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open Finset HeightIncrements

noncomputable section

variable {k m b : ℕ} {U : ℝ}

def scaleUnit (k : ℕ) := 2^97 * (1+Nat.log 2 k)

def groupSize (k : ℕ) := 2^(Nat.log 2 (k/scaleUnit k) / 9)

def charge (k : ℕ) := k / groupSize k + 14 * polynomialScales (groupSize k)

def exponent (k : ℕ) := min k (17 + charge k)

def budget (n k : ℕ) := 2^exponent k * n

theorem unit_pos (k : ℕ) : 0 < scaleUnit k := by
  unfold scaleUnit
  positivity

theorem group_pos (k : ℕ) : 0 < groupSize k := Nat.two_pow_pos _

theorem price (le : m ≤ k) : 14 * polynomialScales m ≤ scaleUnit k * m^8 := by
  have h : m^13 ≤ 2^((Nat.log 2 k+1)*13) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le.trans (Nat.lt_pow_succ_log_self (by decide) k).le) _
  have size := Nat.clog_le_of_le_pow h
  unfold polynomialScales
  split
  · simp
  unfold polynomialCut scaleUnit
  calc
    _ = (14*3*2^84 * (103+Nat.clog 2 (m^13))) * m^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num; omega)

theorem group_small (h : k < scaleUnit k) : groupSize k = 1 := by
  simp [groupSize,Nat.div_eq_of_lt h]

theorem charge_small (h : k < scaleUnit k) : charge k = k := by
  simp [charge,group_small h,polynomialScales]

theorem group_large (h : scaleUnit k ≤ k) :
    scaleUnit k * groupSize k ^ 9 ≤ k ∧ k < 2^9 * (scaleUnit k * groupSize k ^ 9) := by
  have pos : 0 < k/scaleUnit k := Nat.div_pos h (unit_pos k)
  let a := Nat.log 2 (k/scaleUnit k)
  have lo : groupSize k ^ 9 ≤ k/scaleUnit k := by
    rw [groupSize,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a 9)).trans
      (Nat.pow_log_le_self 2 pos.ne')
  have hi : k/scaleUnit k < 2^9 * groupSize k ^ 9 := by
    rw [groupSize,← pow_mul,← pow_add]
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le ?_
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (unit_pos k)).mp lo
  exact ((Nat.div_lt_iff_lt_mul (unit_pos k)).mp hi).trans_eq (by ring)

theorem spending (h : scaleUnit k ≤ k) :
    groupSize k * charge k ≤ k + scaleUnit k * groupSize k ^ 9 := by
  have m : groupSize k ≤ k := by
    apply le_trans _ (group_large h).1
    exact (Nat.le_self_pow (by decide : 9≠0) _).trans
      (Nat.le_mul_of_pos_left _ (unit_pos k))
  rw [charge,mul_add]
  apply Nat.add_le_add
  · exact Nat.mul_div_le k _
  exact (Nat.mul_le_mul_left _ (price m)).trans_eq (by ring)

theorem binomial_cap {a b : ℕ} (le : b ≤ a) (i : ℕ) :
    (a+b)^(i+1) ≤ a^(i+1) + (2^(i+1)-1) * a^i * b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have price : (2^(i+1)-1)*a^i*b*b ≤ (2^(i+1)-1)*a^i*b*a :=
      Nat.mul_le_mul_left _ le
    have co : 2^(i+1+1)-1 = 2*(2^(i+1)-1)+1 := by
      have pos := Nat.two_pow_pos (i+1)
      rw [pow_succ']
      omega
    rw [pow_succ (a+b),co]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    rw [pow_succ a (i+1),pow_succ a i]
    nlinarith only [price]

theorem charge_ninth (k : ℕ) :
    charge k ^ 9 ≤ 2^107 * (1+Nat.log 2 k) * k^8 := by
  have step : 2^107 * (1+Nat.log 2 k) * k^8 = 1024 * scaleUnit k * k^8 := by
    unfold scaleUnit
    ring
  rw [step]
  rcases lt_or_ge k (scaleUnit k) with h|h
  · rw [charge_small h,pow_succ' k 8]
    exact Nat.mul_le_mul_right _ (h.le.trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨lo,hi⟩ := group_large h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (group_pos k) (n:=9))
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left (spending h) 9).trans ((binomial_cap lo 8).trans ?_)
  have cost := Nat.mul_le_mul_right (k^8) hi.le
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.reduceSub] at cost ⊢
  linarith only [cost,Nat.zero_le (scaleUnit k * groupSize k^9 * k^8)]

theorem groupCount_round (k : ℕ) (pm : 0 < m) : groupCount k m ≤ k/m+1 := by
  rw [groupCount_le_iff pm,mul_comm]
  exact ((Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self (k/m))).le

theorem Allowance.charged (f : Allowance polynomialScales k U) :
    U ≤ 17 + (charge k:ℝ) := by
  have h := f _ (group_pos k)
  have step : (groupCount k (groupSize k):ℝ) ≤ (↑(k/groupSize k : ℕ):ℝ) + 1 := by
    exact_mod_cast groupCount_round k (group_pos k)
  have price := mul_le_mul_of_nonneg_left (show rate ≤ 1 by linarith only [growth_upper])
    (show 0 ≤ (groupCount k (groupSize k):ℝ)+1 by positivity)
  rw [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,step,price]

theorem Allowance.ninth (f : Allowance polynomialScales k U) :
    max (U-17) 0 ^ 9 ≤ 2^107 * (1+(Nat.log 2 k:ℝ)) * (k:ℝ)^8 := by
  have cap : max (U-17) 0 ≤ charge k :=
    max_le (by linarith only [f.charged]) (Nat.cast_nonneg _)
  exact (pow_le_pow_left₀ (le_max_right _ _) cap 9).trans (by exact_mod_cast charge_ninth k)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
