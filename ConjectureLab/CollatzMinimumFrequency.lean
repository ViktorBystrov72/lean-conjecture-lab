module

public import ConjectureLab.CollatzMinimumLattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A frequency sufficient for strict descent

The repeated target may vary with the length of the prefix.
The required frequency has not been proved.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem log_limit_of_stays (px : 0 < x) (h : ∀ i, x ≤ orbit shortcut i x) (D : ℕ) :
    log (normalized D) ≤ log x + D/(3*(x:ℝ)) := by
  have r : normalized D ≤ x * exp (D/(3*(x:ℝ))) := by
    rw [normalized,div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr (bottom_le px D)).trans
      ((LinearScan.image_bound px h D).trans_eq (by ring))
  have t := log_le_log (normalized_pos D) r
  rwa [log_mul (by positivity) (exp_pos _).ne',log_exp] at t

theorem visits_of_stays (px : 0 < x) (h : ∀ i, x ≤ orbit shortcut i x)
    (p : 0 < b) (l : 2^a ≤ (3:ℕ)^b) (D y : ℕ) :
    ((visits 0 D y).card:ℝ)*log 2 ≤ log 2 + b*log x +
      (b*log 3-a*log 2+b/(3*(x:ℝ)))*D := by
  have r := visit_bound p l 0 D y
  rw [Nat.zero_min,drift_zero,drift] at r
  have v := mul_le_mul_of_nonneg_left (log_limit_of_stays px h D)
    (by positivity : (0:ℝ) ≤ b)
  linarith only [v,r,show (b:ℝ)*(D/(3*(x:ℝ))) = b/(3*(x:ℝ))*D by ring]

theorem frequency_gain (v : D ≤ 163*(visits 0 D y).card) :
    (D:ℝ)/250000 + 53*(D/24576:ℝ) ≤ log 2 + 53 * log (normalized D) := by
  have s := visit_bound (by decide : 0 < 53) (by decide +kernel : 2^84 ≤ (3:ℕ)^53) 0 D y
  rw [Nat.zero_min,drift_zero,sub_zero,drift] at s
  norm_num only [Nat.cast_ofNat] at s
  have b : 53*log 3-84*log 2+53/24576 ≤ log 2/163 - 1/250000 := by
    linarith only [log_two_gt_d9,log_three_lt_d9]
  have c : (D:ℝ) ≤ 163*((visits 0 D y).card:ℝ) := by exact_mod_cast v
  linarith only [s,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg D),
    mul_le_mul_of_nonneg_right c (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem sparse_of_stays (l : 8192 ≤ x) (h : ∀ i, x ≤ orbit shortcut i x)
    (v : D ≤ 163*(visits 0 D y).card) :
    (D:ℝ)/250000 ≤ log 2 + 53 * log x := by
  have a : (D:ℝ)/(3*x) ≤ D/24576 := by
    have e : (8192:ℝ) ≤ x := by exact_mod_cast l
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [e])
  linarith only [frequency_gain v,a,log_limit_of_stays (by omega) h D]

def Frequent (r : ℕ) := ∀ N : ℕ, ∃ D ≥ N, ∃ y, D ≤ r*(visits 0 D y).card

theorem frequency_drop (f : Frequent 163) (l : 8192 ≤ x) :
    ∃ i, orbit shortcut i x < x := by
  by_contra! h
  obtain ⟨n,t⟩ := exists_nat_gt (250000 * (log 2 + 53 * log (x:ℝ)))
  obtain ⟨D,b,y,v⟩ := f n
  linarith only [sparse_of_stays l h v,t,Nat.cast_le (α := ℝ) |>.mpr b]

theorem frequency_sufficient (f : Frequent 163) : CollatzConjecture := by
  intro x px
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases lt_or_ge x 8192 with h|h
    · exact Tally.small_reaches px h
    obtain ⟨i,e⟩ := frequency_drop f h
    exact reachesOne_of_shortcut_meeting (k := i) (l := 0) rfl
      (ih _ e (shortcut_positive px i))

end
end Minima
end ConjectureLab.Collatz
