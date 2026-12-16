module

public import ConjectureLab.CollatzDigitLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing short blocks by one representative

The synchronization estimate is uniform over the test on both counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {k N j i u x t : ℕ}

def rate (u : ℕ) : ℝ := 2^204 / √((u:ℝ)+1)

theorem rate_pos (u : ℕ) : 0 < rate u := by unfold rate; positivity

theorem one_le_rate (h : 2^u ≤ N) : 1 ≤ rate u*N := by
  have f : (u:ℝ)+1 ≤ N := by
    exact_mod_cast (show u+1 ≤ N from Nat.le_trans Nat.lt_two_pow_self h)
  have d : √((u:ℝ)+1) ≤ N :=
    (sqrt_le_left (by positivity)).mpr (by nlinarith)
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact d.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem group (f : ℕ → ℝ) (k N : ℕ) :
    (∑ i ∈ range (k*N), f i) =
      ∑ i ∈ range N, ∑ r ∈ range k, f (k*i+r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem fail_total (h : 2^u ≤ N) (p : 0 < k) (b : k ≤ 3) :
    ∃ t, total 1 (k*N) (exception t 2) ≤ rate u * N := by
  have f := h.trans (Nat.le_mul_of_pos_left _ p)
  have a := Nat.le_log_of_pow_le (by decide : 1 < 2) f
  have v := Nat.pow_log_le_self 2 (show k*N ≠ 0 by have := Nat.two_pow_pos u; omega)
  have y := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k*N)).le
  let t := Nat.log 2 (k*N)/2
  have e := interval_upper (D:=2) (n:=2) v y (show t = _ from rfl)
    (by decide) (by decide) 1
  have g : 0 ≤ total 1 (k*N) (exception t 2) :=
    sum_nonneg fun _ _ => mark_nonneg _
  have w : √((u:ℝ)+1) ≤ √((Nat.log 2 (k*N):ℝ)+1) :=
    sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right a 1)
  refine ⟨t,?_⟩
  rw [rate,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right w g).trans
  apply e.trans
  push_cast
  have c : (k:ℝ) ≤ 3 := by exact_mod_cast b
  linarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

theorem oscillation (S : Test) (t : ℕ) (a : 0 < x) (l : i < k) (r : j < k) :
    |obs S (x+i)-obs S (x+j)| ≤ exception t (k-1) x := by
  unfold exception
  by_cases h : Together t (k-1) x
  · have u := same_obs S a (by omega) (h.2 i (by omega))
    have v := same_obs S a (by omega) (h.2 j (by omega))
    rw [← u,← v,sub_self,abs_zero]
    exact mark_nonneg _
  rw [yes h]
  exact obs_diff _ _ _ _

def sample (S : Test) (k j N : ℕ) : ℝ := ∑ i ∈ range N, obs S (k*i+j+1)
def sampled (S : Test) (k j N : ℕ) : ℝ := sample S k j N/N

private theorem block_error (S : Test) (p : 0 < k) (b : k ≤ 3) (r : j < k)
    (i t : ℕ) :
    |(∑ a ∈ range k, obs S (k*i+a+1)) - k*obs S (k*i+j+1)| ≤
      k * ∑ a ∈ range k, exception t 2 (1+(k*i+a)) := by
  have e : (∑ _a ∈ range k, obs S (k*i+j+1)) = k*obs S (k*i+j+1) := by simp
  rw [← e,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have v : (∑ _a ∈ range k, exception t 2 (1+k*i)) =
      k*exception t 2 (1+k*i) := by simp
  apply le_trans (b:=∑ _a ∈ range k, exception t 2 (1+k*i))
  · apply sum_le_sum
    intro a h
    have l := mem_range.mp h
    rw [show k*i+a+1=1+k*i+a by omega,show k*i+j+1=1+k*i+j by omega]
    exact oscillation S t (by omega) (show a < 3 by omega) (show j < 3 by omega)
  rw [v]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Nat.add_zero] using single_le_sum
    (f:=fun a => exception t 2 (1+(k*i+a))) (fun _ _ => mark_nonneg _)
    (mem_range.mpr p)

theorem resample (S : Test) (h : 2^u ≤ N) (b : k ≤ 3) (r : j < k) :
    |freq S (k*N) - sampled S k j N| ≤ rate u := by
  have p : 0 < k := by omega
  have y : 0 < N := (Nat.two_pow_pos _).trans_le h
  obtain ⟨t,f⟩ := fail_total h p b
  have w : |count S (k*N) - k*sample S k j N| ≤ k*(rate u * N) := by
    unfold count sample
    rw [group (fun i => obs S (i+1)) k N,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => block_error S p b r i t)).trans
    rw [← mul_sum,← group (fun i => exception t 2 (1+i)) k N]
    exact mul_le_mul_of_nonneg_left f (by positivity)
  rw [freq,sampled,Nat.cast_mul,
    ← mul_div_mul_left (sample S k j N) (N:ℝ) (by positivity : (k:ℝ) ≠ 0),
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < (k:ℝ)*N),
    div_le_iff₀ (by positivity)]
  exact w.trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
