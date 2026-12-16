module

public import ConjectureLab.CollatzDigitDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite total variation estimate for joint first-arrival counts

The test can be any set of pairs of nonnegative integers. No bound on
their size or complexity appears in the estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {M N u : ℕ}

theorem count_range (S : Test) (N : ℕ) : 0 ≤ count S N ∧ count S N ≤ N := by
  refine ⟨sum_nonneg (fun _ _ => mark_nonneg _),?_⟩
  have g : count S N ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum fun _ _ => mark_le _
  simpa using g

theorem count_change (S : Test) (h : M ≤ N) :
    count S M ≤ count S N ∧ count S N ≤ count S M + ((N:ℝ)-M) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have g : 0 ≤ ∑ i ∈ range k, obs S (M+i+1) := sum_nonneg fun _ _ => mark_nonneg _
  have f : (∑ i ∈ range k, obs S (M+i+1)) ≤ ∑ _i ∈ range k, (1:ℝ) :=
    sum_le_sum fun _ _ => mark_le _
  rw [count,count,sum_range_add,Nat.cast_add]
  constructor
  · exact le_add_of_nonneg_right g
  simpa using add_le_add_right f (∑ i ∈ range M, obs S (i+1))

private theorem interval_ratio {a b x y : ℝ} (p : 0 < x) (q : x ≤ y)
    (l : 0 ≤ a) (u : a ≤ x) (f : a ≤ b) (g : b ≤ a+(y-x)) :
    |a/x-b/y| ≤ log y-log x := by
  have v := p.trans_le q
  have e := log_le_sub_one_of_pos (div_pos p v)
  rw [log_div p.ne' v.ne'] at e
  apply le_trans (b:=1-x/y) _ (by linarith only [e])
  rw [abs_le]
  constructor
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left g p.le,
      mul_nonneg l (sub_nonneg.mpr q)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left f p.le,
    mul_le_mul_of_nonneg_right u (sub_nonneg.mpr q)]

private theorem freq_le (S : Test) (p : 0 < M) (h : M ≤ N) :
    |freq S M - freq S N| ≤ log N - log M := by
  obtain ⟨l,r⟩ := count_range S M
  obtain ⟨f,g⟩ := count_change S h
  exact interval_ratio (by positivity) (by exact_mod_cast h) l r f g

theorem freq_distance (S : Test) (p : 0 < M) (q : 0 < N) :
    |freq S M - freq S N| ≤ |log M - log N| := by
  rcases le_total M N with h | h
  · rw [abs_sub_comm (log M)]
    exact (freq_le S p h).trans (le_abs_self _)
  exact (flip (freq_le S q h)).trans (le_abs_self _)

/-- Transport in the two coordinates by p and q. The first error is the
logarithmic mismatch in scale. The second is paid for synchronization. -/
theorem drift (S : Test) (h : 2^u ≤ N) (p q : ℕ) :
    |freq (shift S p q) N - freq S N| ≤
      |p*log 2-q*log 3| + ((p:ℝ)+4*q)*rate u := by
  have n : 0 < N := (Nat.two_pow_pos _).trans_le h
  have g := twos (shift S 0 q) h p
  rw [shift_add,Nat.zero_add,Nat.add_zero] at g
  have l := freq_distance (shift S 0 q) (show 0 < 2^p*N by positivity)
    (show 0 < 3^q*N by positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,add_sub_add_right_eq_sub] at l
  exact (chain (flip g) (chain l (threes S h q))).trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
