module

public import ConjectureLab.CollatzSparseScaleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit leading constant from the fixed-system interval theorem

Every estimate here uses the same countLimit and the same elementary
choice of group size. The exponent of the count polynomial is 16.
After charging all lengths at once there is no additional factor m
per exceptional index.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

open HeightIncrements

noncomputable section

variable {k m n s : ℕ} {U : ℝ}

def base : ℝ := bits 357
def coefficient : ℝ := base * rate

theorem base_low : 8 ≤ base := by
  have a := bits_mono (by positivity) (show (2:ℝ)^8 ≤ 357 by norm_num)
  rw [bits_two,Nat.cast_ofNat] at a
  exact a

theorem base_high : base ≤ 229/27 := by
  have a := bits_mono (by positivity) (show (357:ℝ)^27 ≤ 2^229 by norm_num)
  rw [bits_two,bits_pow,Nat.cast_ofNat,Nat.cast_ofNat] at a
  unfold base
  linarith only [a]

theorem base_pos : 0 < base := by linarith only [base_low]

theorem coefficient_low : 1 ≤ coefficient := by
  have a := bits_mono (by positivity) (show (2:ℝ)^1 ≤ (17/10)^2 by norm_num)
  rw [bits_two,bits_pow,Nat.cast_one,Nat.cast_ofNat] at a
  change 1 ≤ 2*rate at a
  unfold coefficient
  linarith only [a,mul_le_mul_of_nonneg_right base_low growth_lower.le]

theorem coefficient_pos : 0 < coefficient := zero_lt_one.trans_le coefficient_low

theorem coefficient_high : 2*coefficient < 13 := by
  unfold coefficient
  linarith only [mul_le_mul_of_nonneg_right base_high growth_lower.le,growth_upper]

theorem low_cost (pm : 0 < m) :
    15 + 2*rate + 14*countLimit m ≤ 2^95 * 357^m * (m:ℝ)^16 := by
  have u : (countLimit m:ℝ) ≤ 2^90*357^m*(m:ℝ)^16 := by exact_mod_cast count_cap pm
  have one : (1:ℝ) ≤ 357^m*(m:ℝ)^16 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by exact_mod_cast pm))
  linarith only [u,one,growth_upper]

def overhead (m : ℕ) : ℝ := 2^47 * (base*m) * (8*(m:ℝ))^16 * 357^m

theorem Allowance.pay (e : Allowance countLimit k U) (pm : 0 < m) :
    base*m*U ≤ coefficient*k + overhead m := by
  have main := mul_le_mul_of_nonneg_left (e m pm) (Nat.cast_nonneg (α:=ℝ) m)
  have cost := mul_le_mul_of_nonneg_left (low_cost pm) (Nat.cast_nonneg (α:=ℝ) m)
  have g : (m:ℝ)*groupCount k m ≤ k+m := by exact_mod_cast groupCount_cost k m
  have b := mul_le_mul_of_nonneg_right g growth_lower.le
  have h : (m:ℝ)*U ≤ rate*k + 2^95*357^m*(m:ℝ)^16*m := by
    linarith only [main,cost,b]
  unfold coefficient overhead
  linarith only [mul_le_mul_of_nonneg_left h base_pos.le]

def reserve (n s : ℕ) := 47 + 17*Nat.clog 2 n + Nat.clog 2 s

theorem overhead_le (fits : base*m + (reserve n s:ℝ) ≤ (n:ℝ)) :
    (s:ℝ)*overhead m ≤ 2^n := by
  let c := Nat.clog 2 n
  let d := Nat.clog 2 s
  have ns : (n:ℝ) ≤ 2^c := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n
  have ss : (s:ℝ) ≤ 2^d := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) s
  have cap : base*m ≤ 2^c := le_trans
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans fits) ns
  have cap' := (mul_le_mul_of_nonneg_right base_low (Nat.cast_nonneg (α:=ℝ) m)).trans cap
  have pb := base_pos
  calc
    _ = 2^47*s*(base*m)*(8*(m:ℝ))^16*357^m := by unfold overhead; ring
    _ ≤ 2^47*2^d*2^c*((2:ℝ)^c)^16*357^m := by gcongr
    _ = (2:ℝ)^reserve n s*357^m := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      rw [show 47+d+c+c*16=reserve n s by unfold reserve c d; omega]
    _ ≤ _ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      apply (div_le_div_iff_of_pos_right HeightGrid.log_two_pos).mp
      change bits _ ≤ bits _
      rw [bits_product (by positivity) (by positivity),bits_two,bits_two,bits_pow]
      unfold base at fits
      linarith only [fits]

theorem Allowance.at_scale (e : Allowance countLimit k U) (ps : 0 < s)
    (start : (2:ℝ)^n ≤ s*U) :
    (↑(n-(reserve n s+10):ℕ):ℝ)*U ≤ coefficient*k := by
  have un : 0 ≤ U := nonneg_of_mul_nonneg_right
    ((by positivity : (0:ℝ) ≤ 2^n).trans start) (by positivity : (0:ℝ)<s)
  by_cases small : n ≤ reserve n s + 10
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,zero_mul]
    have := coefficient_pos
    positivity
  let b := reserve n s
  let m := ⌊((n:ℝ)-b)/base⌋₊
  have lt : (b:ℝ)+10 < n := by exact_mod_cast (show b+10<n from Nat.lt_of_not_ge small)
  have pm : 0 < m := Nat.floor_pos.mpr
    ((one_le_div base_pos).mpr (by linarith only [lt,base_high]))
  have fits : base*m + (reserve n s:ℝ) ≤ (n:ℝ) := by
    have low : (m:ℝ) ≤ ((n:ℝ)-b)/base :=
      Nat.floor_le (div_nonneg (by linarith only [lt]) base_pos.le)
    change base*m + (b:ℝ) ≤ (n:ℝ)
    linarith only [(le_div_iff₀ base_pos).mp low]
  have loss := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<s)).mp
    ((overhead_le fits).trans start)
  have step : (↑(n-(reserve n s+10):ℕ):ℝ)+1 ≤ base*m := by
    have up : ((n:ℝ)-b)/base < (m:ℝ)+1 := Nat.lt_floor_add_one _
    rw [Nat.cast_sub (Nat.le_of_not_ge small),Nat.cast_add,Nat.cast_ofNat]
    change (n:ℝ) - (b+10) + 1 ≤ base*m
    linarith only [(div_lt_iff₀ base_pos).mp up,base_high]
  linarith only [mul_le_mul_of_nonneg_right step un,loss,e.pay pm]

theorem Allowance.from_observation (e : Allowance countLimit k U) (start : (2:ℝ)^n ≤ U) :
    (↑(n-(57+17*Nat.clog 2 n):ℕ):ℝ)*U ≤ coefficient*k := by
  have v := e.at_scale (s:=1) (n:=n) (by decide) (by simpa using start)
  rwa [show reserve n 1+10 = 57 + 17*Nat.clog 2 n by
    unfold reserve; rw [Nat.clog_one_right]; omega] at v

theorem Allowance.from_pairs (e : Allowance countLimit k U) (un : 0 ≤ U)
    (start : (2:ℝ)^n ≤ k) :
    (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ)*U ≤ coefficient*k := by
  rcases le_or_gt (n*U) (k:ℝ) with small|large
  · have u : (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n _
    exact (mul_le_mul_of_nonneg_right u un).trans
      (small.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) coefficient_low))
  have pn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at large
    exact (Nat.cast_nonneg k).not_gt large
  have v := e.at_scale pn (start.trans large.le)
  rwa [show reserve n n+10 = 57+18*Nat.clog 2 n by unfold reserve; omega] at v

theorem Allowance.both (e : Allowance countLimit k U) (un : 0 ≤ U)
    (start : (2:ℝ)^n ≤ max (k:ℝ) U) :
    (↑(n-(57+18*Nat.clog 2 n):ℕ):ℝ)*U ≤ coefficient*k := by
  rcases le_max_iff.mp start with lo|lo
  · exact e.from_pairs un lo
  have le : n-(57+18*Nat.clog 2 n) ≤ n-(57+17*Nat.clog 2 n) := by omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) un).trans (e.from_observation lo)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale
