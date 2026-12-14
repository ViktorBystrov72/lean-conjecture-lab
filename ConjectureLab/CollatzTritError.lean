module

public import ConjectureLab.CollatzTritSpacing
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding drift by the least input in a segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

variable {M : ℕ}

theorem single_error (p : 0 < x) :
    errorTerm 1 x ≤ 1/(3*x) ∧ 4*errorTerm 1 x ≤ 2/x - 1/(shortcut x:ℝ) := by
  have q : (0:ℝ) < x := by positivity
  have r : (0:ℝ) < shortcut x := by exact_mod_cast (show 0 < shortcut x from shortcut_positive p 1)
  rw [error_gap,show orbit shortcut 1 x = shortcut x by rfl,gap]
  by_cases e : x%2 = 0
  · have w : (2:ℝ)*shortcut x=x := by
      exact_mod_cast (show 2*shortcut x=x by rw [shortcut,ite_eq_left e]; omega)
    have h := congrArg log w
    rw [log_mul (by positivity) r.ne'] at h
    simp only [oddSteps,ite_eq_left e,Nat.cast_one]
    have c : 2/(x:ℝ)=1/(shortcut x:ℝ) := by rw [div_eq_div_iff q.ne' r.ne']; linarith
    constructor
    · linarith only [h,show (0:ℝ) ≤ 1/(3*x) by positivity]
    linarith only [h,c]
  have w : (2:ℝ)*shortcut x=3*x+1 := by
    exact_mod_cast (show 2*shortcut x=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  have u := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (2*shortcut x)/(3*x))
  have a : (2:ℝ)*shortcut x/(3*x) ≤ 1+1/(3*x) := by
    rw [w,add_div,div_self (by positivity)]
  have b : 4*(1/(3*x:ℝ)) ≤ 2/x-1/(shortcut x:ℝ) := by
    field_simp
    linarith only [w]
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at u
  simp only [oddSteps,ite_eq_right e,Nat.zero_add,Nat.cast_one]
  constructor <;> linarith only [a,u,b]

theorem price (h : 0 < M) (v : ∀ i < t, M ≤ orbit shortcut i x) :
    3*M * errorTerm t x ≤ t := by
  induction t with
  | zero => simp [error_gap,gap,orbit,oddSteps]
  | succ t ih =>
    let y := orbit shortcut t x
    have a : M ≤ y := v t (by omega)
    have l : (M:ℝ) ≤ y := by exact_mod_cast a
    have p : 0 < y := h.trans_le a
    have r := (single_error p).1.trans
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 3)))
    have b := (le_div_iff₀ (by positivity : (0:ℝ) < 3*M)).mp r
    rw [error_step t 1,Nat.cast_succ]
    change 3*M*(errorTerm t x + errorTerm 1 y) ≤ _
    linarith only [ih (fun i a => v i (by omega)),b]

theorem count_le (t x : ℕ) : count t x ≤ t := by
  rw [count]
  calc
    _ ≤ ∑ _i ∈ range t, 1 := sum_le_sum fun i _ => by have := bit_cases (orbit shortcut i x); omega
    _ = t := by simp

theorem overshoot (p : 0 < x) (h : log 3 ≤ drift t x) :
    0 < t ∧ ∃ d, 0 < LogTwoThree.diff t d ∧ LogTwoThree.diff t d < errorTerm t x := by
  have l : 0 < t := by
    by_contra! a
    obtain rfl := Nat.eq_zero_of_le_zero a
    simp only [drift,count,range_zero,sum_empty,Nat.cast_zero,zero_mul,add_zero,sub_zero] at h
    exact (log_pos (by norm_num : (1:ℝ) < 3)).not_ge h
  let d := t+1-count t x
  have e : LogTwoThree.diff t d = drift t x - log 3 := by
    rw [LogTwoThree.diff,drift,show (d:ℝ)=(t:ℝ)+1-count t x by
      unfold d; rw [Nat.cast_sub (by have := count_le t x; omega),Nat.cast_add,Nat.cast_one]]
    ring
  have q : LogTwoThree.diff t d ≠ 0 := by
    intro a
    have u := LogTwoThree.uniform_bound l d
    rw [a,abs_zero,mul_zero] at u
    norm_num at u
  exact ⟨l,d,lt_of_le_of_ne (by linarith only [e,h]) (Ne.symm q),
    by linarith only [(drift_bounds p t).2,e]⟩

end
end ConjectureLab.Collatz.LeadTrit
