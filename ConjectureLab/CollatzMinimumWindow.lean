module

public import ConjectureLab.CollatzMinimumApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Frequent targets force exponential growth on the same interval

All estimates are uniform in the left endpoint of the interval
and in the target chosen on each occasion.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def gainOn (N D : ℕ) : ℝ := log (normalized D) - log (normalized N)

def Many (r N D : ℕ) := ∃ y, D-N ≤ r * (visits N D y).card

theorem gain_nonneg (l : N ≤ D) : 0 ≤ gainOn N D :=
  sub_nonneg.mpr (log_le_log (normalized_pos _) (normalized_strict.monotone l))

theorem gain_upper (l : N ≤ D) :
    3 * gainOn N D ≤ ∑ i ∈ Ico N D, 1/(target i:ℝ) := by
  have h := sum_le_sum (s := Ico N D) (fun i _ => log_increment i)
  rw [sum_Ico_sub (fun i => log (normalized i)) l,← mul_sum] at h
  unfold gainOn
  linarith only [h]

theorem window_bound (p : 0 < b) (l : 2^a ≤ (3:ℕ)^b) (h : N ≤ D) (y : ℕ) :
    (((visits N D y).card:ℝ)-1)*log 2 ≤
      b * gainOn N D + (b*log 3 - a*log 2)*((D-N:ℕ):ℝ) := by
  have w := visit_bound p l N D y
  rw [min_eq_left h,drift,drift] at w
  rw [gainOn,Nat.cast_sub h]
  linarith only [w]

theorem frequent_gain (pr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N D : ℕ}, 4*r ≤ D-N → Many r N D → c*(D-N:ℕ) ≤ gainOn N D := by
  have pt : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨a,b,p,l,e⟩ := lower_drift (by positivity : 0 < log 2 / (2*r))
  refine ⟨log 2/(4*r*b),by positivity,?_⟩
  rintro N D h ⟨y,w⟩
  have v : (4:ℝ)*r ≤ ((D-N:ℕ):ℝ) := by exact_mod_cast h
  have k : ((D-N:ℕ):ℝ) ≤ r*((visits N D y).card:ℝ) := by exact_mod_cast w
  have t := mul_le_mul_of_nonneg_right k pt.le
  have u := mul_le_mul_of_nonneg_right v pt.le
  have z := mul_le_mul_of_nonneg_left (window_bound p l (by omega : N ≤ D) y)
    (Nat.cast_nonneg r)
  rw [lt_div_iff₀ (by positivity)] at e
  have j := mul_le_mul_of_nonneg_right e.le (Nat.cast_nonneg (α := ℝ) (D-N))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [t,u,z,j]

theorem frequent_prefix (h : Frequent r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ D ≥ n, c*D ≤ log (normalized D) := by
  have p : 0 < r := by
    obtain ⟨D,u,y,v⟩ := h 1
    by_contra! bad
    rw [show r = 0 by omega,zero_mul] at v
    omega
  obtain ⟨c,u,v⟩ := frequent_gain p
  refine ⟨c,u,fun n => ?_⟩
  obtain ⟨D,l,y,w⟩ := h (max n (4*r))
  refine ⟨D,(le_max_left _ _).trans l,?_⟩
  simpa only [Nat.sub_zero,gainOn,normalized_zero,log_one,sub_zero] using
    v (N := 0) (D := D) (by omega) ⟨y,by simpa only [Nat.sub_zero] using w⟩

end
end Minima
end ConjectureLab.Collatz
