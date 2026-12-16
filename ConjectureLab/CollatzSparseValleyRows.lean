module

public import ConjectureLab.CollatzSparseValleyMass
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short certificates for excluding a range of valley counts

A row includes a pair of fractions of determinant one. We check
only integer inequalities at those two endpoints. Their signs
follow from any verified enclosure of the logarithm ratio.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open LogTwoThree

section

variable {A H n d t p u z k D L R X l j Z : ℕ} {F : Farey}

structure Ratio (A H : ℕ) : Prop where
  positive : 0 < H
  low : (A:ℝ)*Real.log 2 ≤ H*Real.log 3
  high : (H:ℝ)*Real.log 3 ≤ (A+2:ℝ)*Real.log 2

theorem Ratio.binary (n : ℕ) : Ratio (Digits.binary n) (2^n) := by
  obtain ⟨a,b⟩ := Digits.enclosure n
  exact ⟨Nat.two_pow_pos _,by push_cast; exact a,by push_cast; exact b⟩

namespace Farey

def numerator (F : Farey) (A H : ℕ) := 693 * (F.q*H-F.a*(A+2))

def checks (F : Farey) (A H k D : ℕ) : Bool := decide (
  F.q*F.b=F.r*F.a+1 ∧ 0<F.r ∧ F.b≤F.r ∧
  F.a*(A+2)<F.q*H ∧ F.r*H<F.b*A ∧ 46*D+42*k < 29*(F.q+F.r))

theorem row (ratio : Ratio A H) (v : F.checks A H k D = true) :
    F.Valid ∧ (F.numerator A H:ℝ) < 1000*H*diff F.q F.a ∧
      46*D+42*k < 29*(F.q+F.r) := by
  rw [checks,decide_eq_true_eq] at v
  obtain ⟨det,r,small,lo,hi,cap⟩ := v
  have l : (F.a:ℝ)*(A+2) < F.q*H := by exact_mod_cast lo
  have h : (F.r:ℝ)*H < F.b*A := by exact_mod_cast hi
  have hp : (0:ℝ)<H := by exact_mod_cast ratio.positive
  have g := mul_le_mul_of_nonneg_left ratio.high (Nat.cast_nonneg (α:=ℝ) F.a)
  have a : (F.a:ℝ)*Real.log 3 < F.q*Real.log 2 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [g,mul_lt_mul_of_pos_right l HeightGrid.log_two_pos]
  have b : (F.r:ℝ)*Real.log 2 < F.b*Real.log 3 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [mul_le_mul_of_nonneg_left ratio.low (Nat.cast_nonneg (α:=ℝ) F.b),
      mul_lt_mul_of_pos_right h HeightGrid.log_two_pos]
  rw [← Real.log_pow,← Real.log_pow,Real.log_lt_log_iff (by positivity) (by positivity)] at a b
  refine ⟨⟨by exact_mod_cast a,by exact_mod_cast b,det,r,small⟩,?_,cap⟩
  rw [numerator,Nat.cast_mul,Nat.cast_sub lo.le]
  push_cast
  have c := mul_lt_mul_of_pos_right
    (show (693:ℝ)<1000*Real.log 2 by linarith only [Real.log_two_gt_d9])
    (sub_pos.mpr l)
  unfold diff
  linarith only [c,g]

end Farey

theorem Minimum.row_bound (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ratio : Ratio A H) (r : F.checks A H k D = true) (le : oddSteps p z ≤ D) :
    (F.numerator A H:ℝ) < 1000*H*diff p (oddSteps p z) := by
  obtain ⟨v,a,cap⟩ := Farey.row ratio r
  have t := e.scaled_time few (Nat.zero_lt_one) e.pos
  have short : p < F.q+F.r := by omega
  exact a.trans_le (mul_le_mul_of_nonneg_left (v.best e.long short e.powers) (by positivity))

def shrinkTest (A H k n Z : ℕ) (F : Farey) :=
  F.checks A H k (geometricCap n k) && decide (1000*H*k ≤ Z*F.numerator A H)

theorem Minimum.shrink (e : Minimum z p) (few : ABC.valleys p z ≤ k) (ratio : Ratio A H)
    (size : z < 2^n) (F : Farey) (test : shrinkTest A H k n Z F = true) : z < Z := by
  obtain ⟨d,path⟩ := Path.of_word z p
  rw [shrinkTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have g := e.row_bound few ratio test.1
    (path.geometric_cap e.pos size (e.pairs.le.trans few))
  have c := e.log_charge few
  rw [abs_of_pos e.positive_diff] at c
  by_contra! bad
  have h := test.2.trans (Nat.mul_le_mul_right _ bad)
  have u : 1000*(H:ℝ)*k ≤ z*F.numerator A H := by exact_mod_cast h
  have zp : (0:ℝ) < z := by exact_mod_cast e.pos
  linarith only [u,mul_lt_mul_of_pos_left g zp,
    mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ 1000*H by positivity)]

theorem Minimum.initial_cap (e : Minimum z p) (few : ABC.valleys p z ≤ k) :
    z < 2^(148+32*k) := by
  have v := e.valley_limit few (e.run_limit (elementary_run_bound k) few)
  have le : elementaryExponent k ≤ k := min_le_left _ _
  refine (v.trans_le (valleyLimit_bits _ _)).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  unfold startBits
  omega

def massTest (A H k n L R X : ℕ) (F : Farey) :=
  F.checks A H k (splitCap n k L) &&
    decide (X ≤ 2^n ∧ 1000*H*(R*2^n+(k-R)*X) ≤ X*2^n*F.numerator A H)

theorem Minimum.mass_cut (e : Minimum z p) (few : ABC.valleys p z ≤ k)
    (ratio : Ratio A H) (c : Mass z n z p l j) (le : l+j ≤ k) (lo : 0 < L)
    (a : L ≤ l) (b : l ≤ R) (F : Farey) (test : massTest A H k n L R X F = true) :
    z < X := by
  rw [massTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have g := e.row_bound few ratio test.1 (c.bound lo a le)
  by_contra! bad
  have w : 1000*H*(l*2^n+j*X) ≤ X*2^n*F.numerator A H := by
    apply le_trans _ test.2.2
    apply Nat.mul_le_mul_left
    have t := Nat.mul_le_mul_right X (show l+j ≤ R+(k-R) by omega)
    have u := Nat.mul_le_mul_left (R-l) test.2.1
    have l1 := congrArg (fun y => y*X) (Nat.sub_add_cancel b)
    have l2 := congrArg (fun y => y*2^n) (Nat.sub_add_cancel b)
    linarith only [u,t,l1,l2]
  have v : 1000*H*(l*2^n+j*z) ≤ z*2^n*F.numerator A H := by
    rcases Nat.eq_zero_or_pos X with rfl|pos
    · have hp := ratio.positive
      simp only [mul_zero,zero_mul,add_zero] at w
      exact False.elim ((Nat.not_lt_of_ge w) (by have := lo.trans_le a; positivity))
    apply Nat.le_of_mul_le_mul_left _ pos
    have t := Nat.mul_le_mul_left z w
    have u := Nat.mul_le_mul_left (1000*H*(l*2^n)) bad
    linarith only [t,u]
  have zpos := e.pos
  have r : 1000*(H:ℝ)*(l*2^n+j*z) ≤ z*2^n*F.numerator A H := by exact_mod_cast v
  linarith only [r,mul_lt_mul_of_pos_left g (show (0:ℝ)<z*2^n by positivity),
    mul_le_mul_of_nonneg_left (e.mass_cost c) (show (0:ℝ) ≤ 1000*H by positivity)]

theorem Verified.by_minimum (verified : Verified X)
    (elim : ∀ ⦃z p⦄, Minimum z p → ABC.valleys p z ≤ k → X ≤ z → False) :
    ¬Nontrivial k := by
  rintro ⟨x,q,pp,loop,few,high⟩
  have px : 0 < x := zero_lt_one.trans (high 0 (Nat.zero_le _))
  obtain ⟨i,ip,e,h⟩ := rotated px pp loop
  exact elim e (h.le.trans few) (e.above verified (high _ ip.le))

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
