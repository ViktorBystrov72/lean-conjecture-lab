module

public import ConjectureLab.CollatzFluxSecondRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An unconditional obstruction to uniform excursion bounds

Write a = log 3 / log 2. At arbitrarily large starts x = 2^k - 1,
a shortcut height exceeds (x+1)^a times k^(a-1)/12. This rules out
the endpoint exponent even with an arbitrary fixed coefficient.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

def exponent := Real.log 3 / Real.log 2

theorem exponent_gt : 1 < exponent := by
  rw [exponent,lt_div_iff₀ (Real.log_pos (by norm_num)),one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem exponent_pos : 0 < exponent := zero_lt_one.trans exponent_gt

theorem exponent_eq : (2:ℝ)^exponent = 3 := by
  rw [exponent,Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',Real.exp_log (by norm_num)]

theorem power_two (k : ℕ) (a : ℝ) : ((2:ℝ)^k)^a = ((2:ℝ)^a)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

theorem seed_power (i : ℕ) : ((seed i:ℝ)+1)^exponent = 3^(2*i) := by
  rw [← Nat.cast_add_one,seed_add,Nat.cast_pow,Nat.cast_ofNat,power_two,exponent_eq]

theorem log_factor (h : i ≤ 2^m) :
    ((2*i:ℕ):ℝ)^(exponent-1) ≤ (3/2:ℝ)^(m+1) := by
  have l : 2*i ≤ 2^(m+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left _ h
  have a : ((2*i:ℕ):ℝ) ≤ (2:ℝ)^(m+1) := by exact_mod_cast l
  refine (Real.rpow_le_rpow (by positivity) a (sub_nonneg.mpr exponent_gt.le)).trans_eq ?_
  rw [power_two,Real.rpow_sub_one (by norm_num),exponent_eq]

theorem logarithmic_gain (n : ℕ) :
    ∃ i m : ℕ, n < seed i ∧ 0 < i ∧
      ((seed i:ℝ)+1)^exponent * ((2*i:ℕ):ℝ)^(exponent-1) < 12 * (summit i m:ℝ) := by
  obtain ⟨i,r,p,b,h⟩ := tall n (2*n+1) (by omega)
  refine ⟨i,2*n+1,r,p,?_⟩
  rw [seed_power]
  refine (mul_le_mul_of_nonneg_left (log_factor b) (by positivity)).trans_lt ?_
  rw [pow_succ]
  linarith only [h]

theorem endpoint_fails (n : ℕ) (c : ℝ) :
    ∃ x > n, ∃ t, c * ((x:ℝ)+1)^exponent < orbit shortcut t x := by
  obtain ⟨m,b⟩ := pow_unbounded_of_one_lt (8*c) (by norm_num : (1:ℝ) < 3/2)
  let k := m+2*n+1
  have l : 8*c < (3/2:ℝ)^k :=
    b.trans_le (pow_le_pow_right₀ (by norm_num) (show m ≤ k by unfold k; omega))
  obtain ⟨i,r,_,_,h⟩ := tall n k (by unfold k; omega)
  refine ⟨_,r,2*i+3+k,?_⟩
  rw [seed_power]
  change _ < (summit i k:ℝ)
  linarith only [h,mul_lt_mul_of_pos_right l (show (0:ℝ) < 3^(2*i) by positivity)]

theorem scale_gt (q : 0 ≤ β) (h : Scale α β) : exponent < α := by
  by_contra! a
  obtain ⟨x,hx,t,b⟩ := endpoint_fails 0 β
  have e := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx : (1:ℝ) ≤ x) a
  exact b.not_ge ((h x hx t).trans (mul_le_mul_of_nonneg_left (e.trans
    (Real.rpow_le_rpow (by positivity) (by linarith) exponent_pos.le)) q))

theorem estimate_gt (p : 0 ≤ α) (q : 0 ≤ β) (h : Estimate α β) : exponent < α :=
  scale_gt (by positivity) (from_estimate p h)

end
end Flux
end ConjectureLab.Collatz
