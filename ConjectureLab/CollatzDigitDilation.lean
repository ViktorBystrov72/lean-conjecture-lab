module

public import ConjectureLab.CollatzDigitSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubling and tripling the input cutoff act on separate clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real Synchronization
open scoped Classical
noncomputable section

variable {N u : ℕ}

theorem chain {x y z a b : ℝ} (h : |x-y| ≤ a) (g : |y-z| ≤ b) : |x-z| ≤ a+b :=
  (abs_sub_le _ _ _).trans (add_le_add h g)

theorem flip {x y a : ℝ} (h : |x-y| ≤ a) : |y-x| ≤ a := by
  rwa [abs_sub_comm]

private theorem sampled_even (S : Test) (N : ℕ) :
    sampled S 2 1 N = freq (shift S 1 0) N := by
  unfold sampled sample freq count
  congr 1
  exact sum_congr rfl fun i _ => even_obs _ _

private theorem sampled_odd (S : Test) (h : 2^u ≤ N) :
    |sampled S 2 0 N - sampled (shift S 1 1) 3 1 N| ≤ rate u := by
  have p : 0 < N := (Nat.two_pow_pos _).trans_le h
  have f (i : ℕ) :
      |obs S (2*i+0+1)-obs (shift S 1 1) (3*i+1+1)| ≤ mark (0+i < 1) := by
    by_cases d : 0 < i
    · rw [Nat.add_zero,odd_obs S d,sub_self,abs_zero]
      exact mark_nonneg _
    rw [yes (by omega)]
    exact obs_diff _ _ _ _
  rw [sampled,sampled,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_le_iff₀ (by positivity),sample,sample,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => f i).trans
  have w := initial 0 N 1
  rw [Nat.cast_one] at w
  exact w.trans (one_le_rate h)

theorem twice (S : Test) (h : 2^u ≤ N) :
    |freq S (2*N) - freq (shift S 1 0) N| ≤ rate u := by
  rw [← sampled_even]
  exact resample S h (by decide) (by decide)

theorem thrice (S : Test) (h : 2^u ≤ N) :
    |freq (shift S 0 1) (3*N) - freq S N| ≤ 4*rate u := by
  let U : Test := fun t d => S (t-1) d
  have f : shift U 1 0 = S := by funext t d; simp [shift,U]
  have g : shift U 1 1 = shift S 0 1 := by funext t d; simp [shift,U]
  have y := chain (resample (shift U 1 1) h (show 3 ≤ 3 from le_rfl) (show 1 < 3 by decide))
    (chain (flip (sampled_odd U h))
      (chain (flip (resample U h (show 2 ≤ 3 by decide) (show 0 < 2 by decide)))
        (twice U h)))
  rw [f,g] at y
  exact y.trans_eq (by ring)

theorem twos (S : Test) (h : 2^u ≤ N) (p : ℕ) :
    |freq S (2^p*N) - freq (shift S p 0) N| ≤ p*rate u := by
  induction p generalizing S with
  | zero => simp [shift_zero]
  | succ p ih =>
    have e := twice S (h.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos p)))
    have w := chain e (ih (shift S 1 0))
    rw [shift_add,Nat.zero_add,Nat.one_add] at w
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    exact w.trans_eq (by ring)

theorem threes (S : Test) (h : 2^u ≤ N) (q : ℕ) :
    |freq (shift S 0 q) (3^q*N) - freq S N| ≤ 4*q*rate u := by
  induction q with
  | zero => simp [shift_zero]
  | succ q ih =>
    have e := thrice (shift S 0 q)
      (h.trans (Nat.le_mul_of_pos_left N (show 0 < 3^q by positivity)))
    have w := chain e ih
    rw [shift_add,Nat.zero_add] at w
    rw [pow_succ',mul_assoc,Nat.cast_succ]
    exact w.trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
