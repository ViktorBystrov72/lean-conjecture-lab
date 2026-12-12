module

public import ConjectureLab.CollatzUniformWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unbounded ranges of window lengths for all clocks at once

A failure of the exponent 19/39 would supply a rational approximation
to log 2 / log 3 whose denominator is small compared with the length
of the window. Thus each record denominator protects a whole interval
of lengths simultaneously for every nonnegative linear clock.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

variable {a b A H : ℕ}

/-- Necessary arithmetic condition for a failure of the smaller power.
The coefficients of the chosen reading disappear from the conclusion. -/
theorem window_obstruction (coeff : 0 < a+b) (s : Finset ℕ)
    (hits : ∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i)
    (many : 203^39 * H^19 < s.card^39) :
    ∃ P U : ℕ, 0 < P ∧ (8*P)^39 < H^20 ∧
      8*(H:ℝ)*|LogTwoThree.diff P U| < 1 := by
  have hp : 0 < H := by
    by_contra! le
    have empty : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨l,r,_⟩ := hits i hi
      omega
    simp [empty] at many
  obtain ⟨Q,one,eq⟩ := window_root (m := 39) hp (by decide)
  have qp : 0 < Q := by linarith
  have large : 203*Q^19 < (s.card:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 39 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, Nat.mul_comm 19,pow_mul,eq]
    exact_mod_cast many
  obtain ⟨n,p,u,sample,data⟩ := samples_exist (fun i hi => (hits i hi).2.2)
  obtain ⟨t,sub,cnt,box,thin⟩ := sample.scaled (A := A) one eq 1 (by
    intro i hi
    obtain ⟨l,h,_⟩ := hits i hi
    rw [← data i hi]
    exact ⟨l,h⟩)
  change (s.card:ℝ) ≤ 171*Q^19+t.card at cnt
  have lb := one_le_pow₀ (n := 19) one
  have big : 31*Q^19 < (t.card:ℝ)-1 := by linarith only [lb,cnt,large]
  have lots : 1 < t.card := by exact_mod_cast (by linarith : (1:ℝ) < t.card)
  have area : 16*Q^39*(2/Q^20) < t.card := by
    rw [show Q^39 = Q^19*Q^20 by rw [← pow_add], show
      16*(Q^19*Q^20)*(2/Q^20) = 32*Q^19 by field_simp; ring]
    linarith only [cnt,large]
  obtain ⟨P,U,pp,width,low⟩ := small_form coeff (sample.unique.mono sub) (by positivity)
    (by positivity) lots area box thin
  refine ⟨P,U,pp,?_,?_⟩
  · have left := mul_lt_mul_of_pos_right big (by positivity : (0:ℝ) < P)
    have small : 8*(P:ℝ) < Q^20 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ Q^19)
      rw [show Q^19*Q^20 = Q^39 by rw [← pow_add]]
      linarith only [left,width,show 0 ≤ Q^19*P by positivity]
    have high := pow_lt_pow_left₀ small (by positivity) (by decide : 39 ≠ 0)
    rw [← pow_mul,Nat.mul_comm 20,pow_mul,eq] at high
    exact_mod_cast high
  have le := mul_le_mul_of_nonneg_right big.le (abs_nonneg (LogTwoThree.diff P U))
  have scaled := (le_div_iff₀ (by positivity : 0 < Q^20)).mp (le.trans low)
  rw [← eq,show Q^39 = Q^19*Q^20 by rw [← pow_add]]
  linarith only [scaled]


private theorem fixed_rotation : Nonresonant (Real.log 2 / Real.log 3) := by
  have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have lq := Real.log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨by positivity,fun P pp U same => ?_⟩
  rw [← mul_div_assoc,div_eq_iff lq.ne'] at same
  have b := LogTwoThree.uniform_bound pp U
  rw [LogTwoThree.diff,same,sub_self,abs_zero,mul_zero] at b
  norm_num at b

/-- The same Q works for all coefficients, window lengths in the range
and translates, in this order of quantifiers. -/
theorem good_ranges (N : ℕ) :
    ∃ Q > N, ∀ H : ℕ, Q ≤ 2*H → H^20 ≤ (8*Q)^39 →
      ∀ a b : ℕ, 0 < a+b → ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+H ∧ Reading a b i) →
      s.card^39 ≤ 203^39 * H^19 := by
  obtain ⟨Q,gt,good⟩ := fixed_rotation.windows N
  refine ⟨Q,gt,fun H left right a b pos A s hits => ?_⟩
  by_contra! many
  obtain ⟨P,U,pp,sm,bad⟩ := window_obstruction pos s hits many
  have lt : P < Q := by
    by_contra! le
    exact (not_lt_of_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 le) 39)) (sm.trans_le right)
  have sep := good.2 P pp lt U
  have log3 := Real.log_pos (by norm_num : (1:ℝ) < 3)
  have half := LogTwoThree.Digits.low_two.trans
    (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3))
  rw [← mul_div_assoc,div_sub' log3.ne',mul_comm (Real.log 3) (U:ℝ),← LogTwoThree.diff,
    abs_div,abs_of_pos log3,← mul_div_assoc,le_div_iff₀ log3] at sep
  have w : (Q:ℝ) ≤ 2*H := by exact_mod_cast left
  linarith only [bad,sep,half,mul_le_mul_of_nonneg_right w (abs_nonneg (LogTwoThree.diff P U))]

end Periods
end ConjectureLab.Collatz
