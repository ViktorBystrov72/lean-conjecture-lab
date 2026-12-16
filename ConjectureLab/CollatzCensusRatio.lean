module

public import ConjectureLab.CollatzCensusWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Applying the logarithm ratio hypothesis to all period windows

The hypothesis near three allows a separate constant for each
exponent strictly above three. The exact power 38/77 is obtained
using the strict slack already present in the compression rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Periods.Census
noncomputable section
open Finset Intervals

variable {a b H A m n : ℕ} {C : ℝ}

theorem form_windows (cp : 1 ≤ C) (np : 0 < n) (size : 2*n ≤ m)
    (low : Form m n C) (coeff : 0 < a+b) (S : Finset ℕ)
    (hits : ∀ i ∈ S, A ≤ i ∧ i < A+H ∧ Reading a b i) :
    (S.card:ℝ)^(19*m+39*n) ≤ (203+2*C)^(19*m+39*n)*(H:ℝ)^(19*m) := by
  have rate_le : rate^(20*m) ≤ (2:ℝ)^(19*m) := by
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg rate_pos.le _) rate_power _
  exact windows cp np (by omega) (by omega) (by omega) rate_le (by omega)
    (le_of_eq (by ring)) low coeff S hits

private theorem rate_strict : rate^20 < (2:ℝ)^19 := by
  refine rate_power.lt_of_ne ?_
  intro e
  rw [rate,div_pow,div_eq_iff (by positivity)] at e
  have h : (772749:ℕ)^20 = 2^19*400000^20 := by exact_mod_cast e
  have even : 2 ∣ (772749:ℕ)^20 := by
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 19 ≠ 0)) _
  have odd : (772749:ℕ)^20%2 = 1 := by rw [Nat.pow_mod]
  exact (show (0:ℕ) ≠ 1 by decide) ((Nat.mod_eq_zero_of_dvd even).symm.trans odd)

private theorem compression_slack :
    ∃ L : ℕ, 0 < L ∧ rate^(40*L+1) ≤ (2:ℝ)^(38*L) := by
  have p := rate_pos
  have u : 1 < (2:ℝ)^38/rate^40 := by
    rw [one_lt_div (by positivity),show 40=20*2 by decide,show 38=19*2 by decide,
      pow_mul,pow_mul]
    exact pow_lt_pow_left₀ rate_strict (by positivity) (by decide)
  obtain ⟨L,h⟩ := pow_unbounded_of_one_lt rate u
  have l : 0 < L := by
    by_contra! v
    rw [Nat.eq_zero_of_le_zero v,pow_zero] at h
    exact (not_lt_of_ge rate_ge) h
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul,mul_comm] at h
  exact ⟨L,l,by rw [pow_succ]; exact h.le⟩

/-- A two-logarithm bound corresponding to each exponent 3 + 1/t.
No constant at exponent exactly three is assumed. -/
def NearThree : Prop :=
  ∀ t : ℕ, 0 < t → ∃ C : ℝ, 1 ≤ C ∧ Form (2*t+1) t C

/-- Uniform over all translates and all nonnegative clocks.
This statement makes no restriction on the height of any cycle. -/
theorem near_three_windows (input : NearThree) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a b A H : ℕ, 0 < a+b → ∀ S : Finset ℕ,
      (∀ i ∈ S, A ≤ i ∧ i < A+H ∧ Reading a b i) →
      (S.card:ℝ)^77 ≤ K^77*(H:ℝ)^38 := by
  obtain ⟨L,p,rate_le⟩ := compression_slack
  obtain ⟨C,c,low⟩ := input (39*L) (by omega)
  refine ⟨203+2*C,by linarith only [c],?_⟩
  intro a b A H coeff S hits
  have e := windows (w:=77*L) c (by omega) (by omega) (by omega) (by omega)
    rate_le (by omega) (le_of_eq (by ring)) low coeff S hits
  have cp : 0 < C := by linarith only [c]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) p.ne').mp
  rwa [mul_pow,← pow_mul,← pow_mul,← pow_mul]

end
end ConjectureLab.Collatz.Periods.Census
