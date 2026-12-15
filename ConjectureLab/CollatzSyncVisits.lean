module

public import ConjectureLab.CollatzSyncDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many usable times on any path with at most sixty-one odd inputs per hundred steps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def spot (s x i : ℕ) := if close s x i then 1 else 0
def visits (t x i : ℕ) := ∑ s ∈ range t, spot s x i

theorem buffer_cost (s x i : ℕ) :
    buffer (s+1) x i ≤ (3:ℝ)^tick (orbit shortcut s (x+i)) * (129/128) *
      2^spot s x i * buffer s x i := by
  have e := buffer_lower s x i
  have g := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (n := tick (orbit shortcut s (x+i))) (by norm_num : (1:ℝ)≤3))
    ((by positivity : 0 ≤ (2:ℝ)^s).trans e)
  apply (buffer_step s x i).trans
  by_cases h : close s x i
  · rw [spot,ite_eq_left h,pow_one]
    linarith only [g,e,show 0 ≤ (2:ℝ)^s by positivity]
  rw [spot,ite_eq_right h,pow_zero]
  linarith only [g,distant_buffer h]

theorem buffer_total (t x i : ℕ) :
    buffer t x i ≤ (3:ℝ)^oddSteps t (x+i) * (129/128)^t * 2^visits t x i * (i+1) := by
  induction t with
  | zero => simp [buffer,orbit,oddSteps,visits]; linarith
  | succ t ih =>
    have l := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (3:ℝ)^tick (orbit shortcut t (x+i)) * (129/128) * 2^spot t x i)
    refine ((buffer_cost t x i).trans l).trans_eq ?_
    unfold visits
    rw [next_odd,pow_add,sum_range_succ,pow_add (2:ℝ),pow_succ]
    ring

theorem visit_rate (p : 0 < n) :
    (3:ℝ)^(61*n) * (129/128)^(100*n) * 2^n * 2^n < 2^(100*n) := by
  have b := pow_lt_pow_left₀ (by norm_num :
    (3:ℝ)^61*(129/128)^100*2*2 < 2^100) (by positivity) p.ne'
  simpa only [mul_pow,← pow_mul] using b

theorem many_visits (p : 0 < n) (b : i+1 ≤ 2^n) (l : oddSteps (100*n) (x+i) ≤ 61*n) :
    n < visits (100*n) x i := by
  by_contra! h
  have a := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) l
  have c := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h
  have d : (i:ℝ)+1 ≤ 2^n := by exact_mod_cast b
  apply (visit_rate p).not_ge
  refine ((buffer_lower (100*n) x i).trans (buffer_total _ _ _)).trans ?_
  gcongr

end
end ConjectureLab.Collatz.Synchronization
