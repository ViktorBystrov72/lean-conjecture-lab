module

public import ConjectureLab.CollatzSyncIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp order for a finite synchronization deadline and agreement of all readings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

variable {A N D : ℕ}

theorem half_root (e : s = t/2) :
    √((t:ℝ)+1) ≤ 2*√((s:ℝ)+1) ∧ √((s:ℝ)+1) ≤ 2^s := by
  have h : (t:ℝ)+1 ≤ 2*((s:ℝ)+1) := by
    exact_mod_cast (show t+1 ≤ 2*(s+1) by omega)
  have b : (s:ℝ)+1 ≤ 2^s := by exact_mod_cast Nat.lt_two_pow_self (n := s)
  constructor
  · apply (sqrt_le_left (by positivity)).mpr
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith
  exact (sqrt_le_left (by positivity)).mpr (b.trans (by nlinarith))

theorem interval_upper (l : 2^t ≤ N) (u : N ≤ 2^(t+1)) (e : s = t/2)
    (a : 0 < n) (w : D+1 ≤ 2^n) (A : ℕ) :
    √((t:ℝ)+1)*total A N (exception s D) ≤ 2^201*n*N := by
  have g : √((s:ℝ)+1)*tail D s ≤ 2^198*n := by
    simpa only [pow_zero,one_mul,zero_add,add_zero,Nat.sub_zero,tail] using
      prefix_rate (r := 0) (b := 0) (by norm_num) (Nat.zero_le s) a
        (by omega) (D := D) (by simpa using w)
  have z : (2:ℝ)^s * 2^s ≤ N := by
    rw [← pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s+s ≤ t)).trans l
  have v := (interval_tail l u (by omega : s ≤ t) A D).2
  have p : 0 ≤ total A N (exception s D) := sum_nonneg (fun _ _ => mark_nonneg _)
  have r := (mul_le_mul_of_nonneg_right (half_root e).1 p).trans
    (mul_le_mul_of_nonneg_left v (by positivity))
  have j := mul_le_mul_of_nonneg_right (half_root e).2 (by positivity : (0:ℝ) ≤ 2^s)
  have c : (N:ℝ) ≤ n*N := le_mul_of_one_le_left (by positivity) (by exact_mod_cast a)
  linarith only [r,j,z,c,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α := ℝ) N),
    Nat.cast_nonneg (α := ℝ) N]

/-- The lower bound concerns the joint event, not disagreement of readings alone. -/
theorem interval_order (p : 0 < N) (e : s = Nat.log 2 N / 2)
    (a : 0 < k) (l : 2^k ≤ D+1) (w : D+1 ≤ 2^n) (A : ℕ) :
    (k:ℝ)*N ≤ 2*√((k:ℝ)^2+3*((s-k:ℕ):ℝ))*total A N (exception s D) ∧
      √((Nat.log 2 N:ℝ)+1)*total A N (exception s D) ≤ 2^201*n*N := by
  have h := Nat.pow_log_le_self 2 p.ne'
  have u := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have b : 0 < n := lt_of_not_ge fun y => by
    rw [Nat.eq_zero_of_le_zero y,pow_zero] at w
    have := Nat.lt_two_pow_self (n := k)
    omega
  refine ⟨?_,interval_upper h u e b w A⟩
  have q := (interval_tail h u (by omega : s ≤ Nat.log 2 N) A D).1
  have v := mul_le_mul_of_nonneg_right (sharp_order a l w s).1 (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_assoc] at v
  exact v.trans ((mul_le_mul_of_nonneg_left q (sqrt_nonneg _)).trans_eq (by ring))

end
end ConjectureLab.Collatz.Synchronization
