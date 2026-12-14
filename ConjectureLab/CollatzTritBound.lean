module

public import ConjectureLab.CollatzTritPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A telescoping estimate for the accumulated logarithmic error
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

theorem reciprocal_bill (p : 0 < x) (t : ℕ) :
    4*errorTerm t x + reciprocal x t ≤ (∑ i ∈ range t, reciprocal x i) + 1/x := by
  induction t with
  | zero => simp [reciprocal,error_gap,orbit,gap,oddSteps]
  | succ t ih =>
    have h := (single_error (shortcut_positive p t)).2
    have u : reciprocal x (t+1) = 1/(shortcut (orbit shortcut t x):ℝ) := by
      rw [reciprocal,shortcut_orbit_add]; rfl
    rw [error_step t 1,sum_range_succ,u]
    unfold reciprocal at ih ⊢
    rw [show (2:ℝ)=1+1 by norm_num,add_div] at h
    linarith only [h,ih]

theorem packed_error (p : 0 < x) (h : ∀ i < t, 3145728 ≤ orbit shortcut i x) :
    12582912 * errorTerm t x ≤ 2*t/3+7 := by
  rcases t with _|t
  · norm_num [error_gap,orbit,oddSteps,gap]
  have a : 1/(x:ℝ) ≤ 1/3145728 := reciprocal_cap (h 0 (by omega))
  have v := reciprocal_sum h
  linarith only [v,a,reciprocal_bill p (t+1),
    show 0 ≤ reciprocal x (t+1) by unfold reciprocal; positivity]

open LogTwoThree

theorem positive_endpoint : 585/1000000 ≤ diff 11025 6956 := by
  have a : 1000000*(3:ℝ)^6956 ≤ 999415*2^11025 := by
    exact_mod_cast (by decide +kernel : 1000000*(3:ℕ)^6956 ≤ 999415*2^11025)
  have v : (3:ℝ)^6956/2^11025 ≤ 999415/1000000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rwa [mul_comm _ 1000000]
  have e := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ)<2^11025/3^6956)
  rw [inv_div,log_div (by positivity) (by positivity),log_pow,log_pow] at e
  exact le_trans (by norm_num : (585:ℝ)/1000000 ≤ 1-999415/1000000)
    ((sub_le_sub_left v 1).trans e)

theorem negative_endpoint : diff 1054 665 < 0 := by
  have a : (2:ℝ)^1054 < 3^665 := by exact_mod_cast (by decide +kernel : (2:ℕ)^1054 < 3^665)
  have v := log_lt_log (by positivity) a
  rw [log_pow,log_pow] at v
  rw [diff]
  exact sub_neg.mpr v

theorem farey (l : t < 12079) (g : 0 < diff t d) :
    2*(t:ℝ)/3+7 < 12582912*diff t d := by
  have q : 0 < t := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [diff,Nat.cast_zero,zero_mul,zero_sub] at g
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ d*log 3))) g
  have h : 1054*d < 665*t := by
    by_contra! h
    have b : (665:ℝ)*t ≤ 1054*d := by exact_mod_cast h
    have e := mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
    have a := mul_neg_of_pos_of_neg (show (0:ℝ) < t by positivity) negative_endpoint
    unfold diff at g a
    push_cast at a
    linarith only [g,e,a]
  have b : 11025*d ≤ 6956*t := by
    by_contra! v
    have e : t = 11025*(665*t-1054*d)+1054*(11025*d-6956*t) := by omega
    omega
  let A := 665*t-1054*d
  let B := 6956*t-11025*d
  have u : 1 ≤ A := by unfold A; omega
  have e : t+1054*B = 11025*A := by unfold A B; omega
  have f : d+665*B = 6956*A := by unfold A B; omega
  have e' : (t:ℝ)+1054*B = 11025*A := by exact_mod_cast e
  have f' : (d:ℝ)+665*B = 6956*A := by exact_mod_cast f
  have id : diff t d + B*diff 1054 665 = A*diff 11025 6956 := by
    unfold diff
    push_cast
    linarith only [congrArg (· * log 2) e',congrArg (· * log 3) f']
  have up := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg B) negative_endpoint.le
  have dn := mul_le_mul_of_nonneg_left positive_endpoint (Nat.cast_nonneg A)
  have a : (1:ℝ) ≤ A := by exact_mod_cast u
  linarith only [a,id,up,dn,e',Nat.cast_nonneg (α:=ℝ) B]

end
end ConjectureLab.Collatz.LeadTrit
