module

public import ConjectureLab.CollatzCensusRatio
public import ConjectureLab.CollatzCurveGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Irrationality exponent and translated windows

This is a conditional transfer. Neither the exponent bound nor
an asymptotic linear-form bound is added as an axiom.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Periods.Census
noncomputable section
open Finset Filter CurveBounds

variable {m n : ℕ}

/-- A finite initial range is covered by the elementary uniform
logarithmic estimate already available for arbitrary periods. -/
theorem of_eventual
    (input : ∀ᶠ P : ℕ in atTop, ∀ U : ℕ, 1 ≤ (P:ℝ)^m*|gap P U|^n) :
    ∃ C : ℝ, 1 ≤ C ∧ Form m n C := by
  obtain ⟨M,h⟩ := eventually_atTop.mp input
  let B : ℝ := 16*((M:ℝ)+1)^15
  have f : 1 ≤ ((M:ℝ)+1)^15 := one_le_pow₀ (by simp)
  have e : 1 ≤ B := by unfold B; linarith only [f]
  have a := one_le_pow₀ (n:=n) e
  refine ⟨B^n,a,?_⟩
  intro P U pp
  change 1 ≤ B^n*(P:ℝ)^m*|gap P U|^n
  rcases le_or_gt M P with l|l
  · rw [mul_assoc]
    exact (h P l U).trans (le_mul_of_one_le_left (by positivity) a)
  have q : (1:ℝ) ≤ P := by exact_mod_cast pp
  have g : (P:ℝ) ≤ M+1 := by exact_mod_cast (by omega : P ≤ M+1)
  have u : 1 ≤ 16*(P:ℝ)^15*|gap P U| := LogTwoThree.uniform_bound pp U
  have z : 1 ≤ B*|gap P U| := u.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) g 15) (by norm_num))
    (abs_nonneg _))
  have k := one_le_pow₀ (n:=n) z
  rw [mul_pow] at k
  exact k.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans a) (one_le_pow₀ q)) (by positivity))

/-- The exponent is that of log 2 / log 3 in the convention used in
the curve-period interface. -/
theorem of_three (h : exponent alpha ≤ 3) : NearThree := by
  intro t tp
  have p : (0:ℝ) < t := by exact_mod_cast tp
  have upper : exponent alpha < ((2+(1+1/t) : ℝ) : EReal) := by
    apply lt_of_le_of_lt h
    change ((3:ℝ) : EReal) < _
    rw [EReal.coe_lt_coe_iff]
    linarith only [show (0:ℝ) < 1/t by positivity]
  apply of_eventual
  filter_upwards [CurveBounds.gap_lower upper] with P a
  intro U
  have u := pow_le_pow_left₀ zero_le_one (a U) t
  rw [one_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ P),
    show (1+(1+1/(t:ℝ)))*t = ((2*t+1:ℕ):ℝ) by push_cast; field_simp; ring,
    Real.rpow_natCast] at u
  exact u

theorem windows_of_three (h : exponent alpha ≤ 3) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b A H : ℕ, 0 < a+b → ∀ S : Finset ℕ,
      (∀ i ∈ S, A ≤ i ∧ i < A+H ∧ Reading a b i) →
      (S.card:ℝ)^77 ≤ K^77*(H:ℝ)^38 :=
  near_three_windows (of_three h)

/-- A uniform eventual lower bound may be supplied just for U ≤ P.
The complementary range follows from the size of log 3. -/
theorem eventual_windows (np : 0 < n) (size : 2*n ≤ m)
    (input : ∀ᶠ P : ℕ in atTop, ∀ U : ℕ, U ≤ P →
      1 ≤ (P:ℝ)^((m:ℝ)/n)*|gap P U|) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b A H : ℕ, 0 < a+b → ∀ S : Finset ℕ,
      (∀ i ∈ S, A ≤ i ∧ i < A+H ∧ Reading a b i) →
      (S.card:ℝ)^(19*m+39*n) ≤ K^(19*m+39*n)*(H:ℝ)^(19*m) := by
  have u : ∀ᶠ P : ℕ in atTop, ∀ U : ℕ, 1 ≤ (P:ℝ)^m*|gap P U|^n := by
    filter_upwards [input,eventually_ge_atTop 1] with P a pp
    intro U
    rcases le_or_gt U P with l|l
    · have t := pow_le_pow_left₀ zero_le_one (a U l) n
      rw [one_pow,mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ P),
        div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.rpow_natCast] at t
      exact t
    have p : (1:ℝ) ≤ P := by exact_mod_cast pp
    have e : (P:ℝ)+1 ≤ U := by exact_mod_cast l
    have d := mul_le_mul_of_nonneg_right e (zero_le_one.trans log_three.le)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by norm_num : (2:ℝ) ≤ 3)) (show (0:ℝ) ≤ P by positivity)
    have g : 1 ≤ |gap P U| := by
      apply le_trans _ (neg_le_abs _)
      unfold gap
      linarith only [d,h,log_three]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ p) (one_le_pow₀ g)
  obtain ⟨C,c,low⟩ := of_eventual u
  refine ⟨203+2*C,by linarith only [c],?_⟩
  intro a b A H coeff S hits
  exact form_windows c np size low coeff S hits

end
end ConjectureLab.Collatz.Periods.Census
