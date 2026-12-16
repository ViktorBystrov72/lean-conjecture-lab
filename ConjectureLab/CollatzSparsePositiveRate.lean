module

public import ConjectureLab.CollatzSparsePositiveBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite-argument estimates with the exact exponential base

Take the group size to be the floor of a real number using the
exact logarithm of 440. Integer powers of two majorize all the
remaining factors without changing the leading constant.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

noncomputable section

variable {k m n s : ℕ} {U : ℝ}

def beta : ℝ := bits 440
def leading : ℝ := beta*slope

theorem beta_lower : 8 ≤ beta := by
  have a := bits_mono (by positivity) (show (2:ℝ)^8 ≤ 440 by norm_num)
  rw [bits_two] at a
  norm_num only [Nat.cast_ofNat] at a
  exact a

theorem beta_upper : beta ≤ 9 := by
  have a := bits_mono (by positivity) (show (440:ℝ) ≤ 2^9 by norm_num)
  rw [bits_two] at a
  norm_num only [Nat.cast_ofNat] at a
  exact a

theorem beta_pos : 0 < beta := by linarith only [beta_lower]

theorem leading_lower : 1 ≤ leading := by
  unfold leading
  linarith only [slope_half,mul_le_mul_of_nonneg_right beta_lower slope_pos.le]

theorem leading_upper : leading ≤ 8 := by
  unfold leading
  linarith only [slope_lt,mul_le_mul_of_nonneg_right beta_upper slope_pos.le]

theorem leading_pos : 0 < leading := zero_lt_one.trans_le leading_lower

theorem low_order (pm : 0 < m) : 15 + 2*slope ≤ (cost m:ℝ) := by
  have le : 17 ≤ cost m := by
    unfold cost
    exact ((show 17 ≤ 2^100 by norm_num).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos pm))).trans (Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide : 0 < 440)))
  have u : (17:ℝ) ≤ cost m := by exact_mod_cast le
  linarith only [slope_lt,u]

theorem Bound.pay (e : Bound k U) (pm : 0 < m) :
    beta*m*U ≤ leading*k + 2*beta*m*cost m := by
  have main := mul_le_mul_of_nonneg_left (e m pm) (Nat.cast_nonneg (α:=ℝ) m)
  have a := mul_le_mul_of_nonneg_left (low_order pm) (Nat.cast_nonneg (α:=ℝ) m)
  have g : (m:ℝ)*groupCount k m ≤ k+m := by exact_mod_cast groupCount_cost k m
  have b := mul_le_mul_of_nonneg_right g slope_pos.le
  have s : (m:ℝ)*U ≤ slope*k + 2*m*cost m := by linarith only [main,a,b]
  unfold leading
  linarith only [mul_le_mul_of_nonneg_left s beta_pos.le]

def reserve (n s : ℕ) := 47 + 19*Nat.clog 2 n + Nat.clog 2 s

theorem fit_exponential (fits : beta*m + (reserve n s:ℝ) ≤ (n:ℝ)) :
    (2:ℝ)^reserve n s * 440^m ≤ 2^n := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  apply (div_le_div_iff_of_pos_right HeightGrid.log_two_pos).mp
  change bits _ ≤ bits _
  rw [bits_product (by positivity) (by positivity),bits_two,bits_two,bits_pow]
  unfold beta at fits
  linarith only [fits]

theorem charge_identity (m s : ℕ) :
    (s:ℝ)*(2*beta*m*cost m) = 2^47*s*(beta*m)*(8*(m:ℝ))^18*440^m := by
  unfold cost
  push_cast
  ring

theorem charge (fits : beta*m + (reserve n s:ℝ) ≤ (n:ℝ)) :
    (s:ℝ)*(2*beta*m*cost m) ≤ 2^n := by
  let c := Nat.clog 2 n
  let d := Nat.clog 2 s
  have ns : (n:ℝ) ≤ 2^c := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n
  have ss : (s:ℝ) ≤ 2^d := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) s
  have cap : beta*m ≤ 2^c := le_trans
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans fits) ns
  have cap' := (mul_le_mul_of_nonneg_right beta_lower (Nat.cast_nonneg (α:=ℝ) m)).trans cap
  have pb := beta_pos
  rw [charge_identity]
  apply le_trans _ (fit_exponential fits)
  calc
    _ ≤ 2^47*2^d*2^c*((2:ℝ)^c)^18*440^m := by
      gcongr
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      rw [show 47+d+c+c*18=reserve n s by unfold reserve c d; omega]

def discount (n s : ℕ) : ℕ := reserve n s + 10

theorem Bound.at_scale (e : Bound k U) (ps : 0 < s) (start : 2^n ≤ (s:ℝ)*U) :
    (↑(n - discount n s : ℕ):ℝ)*U ≤ leading*k := by
  have un : 0 ≤ U := nonneg_of_mul_nonneg_right
    ((by positivity : (0:ℝ) ≤ 2^n).trans start) (by positivity : (0:ℝ) < s)
  by_cases small : n ≤ discount n s
  · rw [Nat.sub_eq_zero_of_le small,Nat.cast_zero,zero_mul]
    have := leading_pos
    positivity
  let b := reserve n s
  let m := ⌊((n:ℝ)-b)/beta⌋₊
  have lt : (b:ℝ)+10 < n := by
    exact_mod_cast (show b+10 < n from Nat.lt_of_not_ge small)
  have pm : 0 < m := Nat.floor_pos.mpr
    ((one_le_div beta_pos).mpr (by linarith only [lt,beta_upper]))
  have fits : beta*m + (reserve n s:ℝ) ≤ (n:ℝ) := by
    have low : (m:ℝ) ≤ ((n:ℝ)-b)/beta :=
      Nat.floor_le (div_nonneg (by linarith only [lt]) beta_pos.le)
    change beta*m + (b:ℝ) ≤ (n:ℝ)
    linarith only [(le_div_iff₀ beta_pos).mp low]
  have loss := (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<s)).mp
    ((charge fits).trans start)
  have step : (↑(n-discount n s:ℕ):ℝ)+1 ≤ beta*m := by
    have up : ((n:ℝ)-b)/beta < (m:ℝ)+1 := Nat.lt_floor_add_one _
    rw [Nat.cast_sub (Nat.le_of_not_ge small),discount,Nat.cast_add,Nat.cast_ofNat]
    change (n:ℝ) - (b+10) + 1 ≤ beta*m
    linarith only [(div_lt_iff₀ beta_pos).mp up,beta_upper]
  have total := mul_le_mul_of_nonneg_right step un
  linarith only [total,loss,e.pay pm]

theorem Bound.inverse (e : Bound k U) (start : (2:ℝ)^n ≤ U) :
    (↑(n - (57 + 19*Nat.clog 2 n) : ℕ):ℝ)*U ≤ leading*k := by
  have v := e.at_scale (s:=1) (n:=n) (by decide) (by simpa using start)
  rwa [show discount n 1 = 57 + 19*Nat.clog 2 n by
    unfold discount reserve; rw [Nat.clog_one_right]; omega] at v

theorem Bound.direct (e : Bound k U) (un : 0 ≤ U) (start : (2:ℝ)^n ≤ k) :
    (↑(n - (57 + 20*Nat.clog 2 n) : ℕ):ℝ)*U ≤ leading*k := by
  rcases le_or_gt (n*U) (k:ℝ) with small|large
  · have u : (↑(n-(57+20*Nat.clog 2 n):ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n _
    exact (mul_le_mul_of_nonneg_right u un).trans
      (small.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) leading_lower))
  have pn : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at large
    exact (Nat.cast_nonneg k).not_gt large
  have v := e.at_scale pn (start.trans large.le)
  rwa [show discount n n = 57 + 20*Nat.clog 2 n by unfold discount reserve; omega] at v

theorem Bound.rate (e : Bound k U) (un : 0 ≤ U) (start : (2:ℝ)^n ≤ max (k:ℝ) U) :
    (↑(n - (57 + 20*Nat.clog 2 n) : ℕ):ℝ)*U ≤ leading*k := by
  rcases le_max_iff.mp start with lo|lo
  · exact e.direct un lo
  have le : n - (57 + 20*Nat.clog 2 n) ≤ n - (57 + 19*Nat.clog 2 n) := by omega
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast le) un).trans (e.inverse lo)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
