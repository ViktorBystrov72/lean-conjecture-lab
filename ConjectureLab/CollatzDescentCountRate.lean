module

public import ConjectureLab.CollatzDescentJoin
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact exponential rate of the unweighted count

The convergence threshold rules out an eventual upper bound
with any smaller base. Concatenation then upgrades this
obstruction to a limit along all lengths by Fekete's lemma.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Real

def rootCount (k : ℕ) := count k ^ (k:ℝ)⁻¹

theorem rootCount_pos (k : ℕ) : 0 < rootCount k :=
  rpow_pos_of_pos (zero_lt_one.trans_le (count_ge k)) _

theorem rootCount_le (p : k ≠ 0) : rootCount k ≤ rate := by
  have h := rpow_le_rpow (count_nonneg k) (count_bound k) (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rwa [pow_rpow_inv_natCast rate_pos.le p] at h

theorem count_no_bound (p : 0 < L) (b : L < rate) (c : ℝ) :
    ¬ ∀ᶠ k in atTop, count k ≤ c*L^k := by
  intro h
  obtain ⟨t,u,v⟩ := exists_between b
  have a := p.trans u
  apply v.not_ge
  apply (share_iff a).mp
  refine Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (div_nonneg p.le a.le) ((div_lt_one a).mpr u)).mul_left c) ?_
  filter_upwards [h] with k e
  rw [Real.norm_eq_abs,abs_of_nonneg (share_nonneg a k),share,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right e (by positivity)

theorem inv_count : Submultiplicative (fun n => (count n)⁻¹) := by
  intro i j
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos (zero_lt_one.trans_le (count_ge i))
    (zero_lt_one.trans_le (count_ge j))) (count_join i j)

theorem rootCount_above (p : 0 < L) (h : L < rate) :
    ∀ᶠ k in atTop, L < rootCount k := by
  have ex : ∃ n : ℕ, n ≠ 0 ∧ L^n < count n := by
    by_contra! b
    apply count_no_bound p h 1
    filter_upwards [eventually_ne_atTop 0] with n a
    simpa only [one_mul] using b n a
  obtain ⟨n,hn,b⟩ := ex
  have a : L < rootCount n := by
    have l := rpow_lt_rpow (pow_nonneg p.le _) b (by positivity : 0 < (n:ℝ)⁻¹)
    rwa [pow_rpow_inv_natCast p.le hn] at l
  have e : (count n)⁻¹ ^ (n:ℝ)⁻¹ < L⁻¹ := by
    rw [inv_rpow (count_nonneg _)]
    exact (inv_lt_inv₀ (rootCount_pos _) p).mpr a
  have g := inv_count.eventually_rpow_lt_of_rpow_lt
    (fun _ => inv_nonneg.mpr (count_nonneg _)) hn e
  filter_upwards [g] with i l
  rw [inv_rpow (count_nonneg _)] at l
  exact (inv_lt_inv₀ (rootCount_pos _) p).mp l

theorem rootCount_limit : Tendsto rootCount atTop (nhds rate) := by
  apply tendsto_order.mpr
  constructor
  · intro L h
    rcases lt_or_ge 0 L with p|p
    · exact rootCount_above p h
    exact Eventually.of_forall fun n => p.trans_lt (rootCount_pos n)
  intro L h
  exact (eventually_ne_atTop 0).mono fun _ p => (rootCount_le p).trans_lt h

end
end Descent
end ConjectureLab.Collatz
