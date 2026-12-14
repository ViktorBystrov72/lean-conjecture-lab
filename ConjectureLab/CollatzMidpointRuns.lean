module

public import ConjectureLab.CollatzMidpointMaxima
public import ConjectureLab.CollatzTailWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Competitors at the end of a run of odd inputs

If 3^u divides the start, then any path with u extra odd
inputs loses a factor strictly greater than two in slope.
The competing path can take arbitrarily many steps.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

theorem extra_time (run : 2^d ∣ n+1) (tri : 3^u ∣ n) (pu : 0 < u)
    (a : Path (s+d) (d+u) x (orbit shortcut d n)) : 2*3^u < 2^s := by
  obtain ⟨v,rfl⟩ := tri
  have b := meeting_odd_run_blocks run a.1.symm a.2
  rw [Nat.mul_div_cancel_left _ (by positivity)] at b
  have rem : 0 < x%2^s := by
    by_contra! l
    obtain ⟨w,rfl⟩ := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero l)
    have c := a.2
    rw [oddSteps_add,(halves s w).2,(halves s w).1] at c
    have := oddSteps_le d w
    omega
  have eq := Nat.mod_add_div x (2^s)
  rw [← b] at eq
  have p := shortcut_count_lower (s+d) x
  rw [a.1,a.2,pow_add 3,pow_add 2,mul_assoc (2^s),shortcut_odd_run run,
    mul_left_comm (2^s),mul_assoc (3^d)] at p
  have q := Nat.le_of_mul_le_mul_left p (by positivity)
  rw [mul_add,mul_one,mul_add,mul_one,mul_left_comm (2^s)] at q
  have g := Nat.mul_le_mul_left (3^u) (show 2^s*v+1 ≤ x by omega)
  rw [mul_add,mul_one] at g
  have w : 2*3^u ≤ 2^s := by omega
  refine lt_of_le_of_ne w (fun e => ?_)
  have dv : 3 ∣ 2^s := e ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 pu.ne') _
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dv)

theorem extra_loss (run : 2^d ∣ n+1) (tri : 3^u ∣ n) (pu : 0 < u)
    (a : Path i (d+u) x (orbit shortcut d n)) : 2*gain i (d+u) < gain d d := by
  have c := oddSteps_le i x
  rw [a.2] at c
  obtain ⟨s,e⟩ : ∃ s, i = s+d := ⟨i-d,by omega⟩
  subst i
  have b : (2:ℝ)*3^u < 2^s := by exact_mod_cast extra_time run tri pu a
  rw [add_comm d u,gain_add,← mul_assoc]
  apply mul_lt_of_lt_one_left (gain_pos _ _)
  rw [gain,← mul_div_assoc,div_lt_one (by positivity)]
  exact b

theorem gain_run (l : u ≤ t) : gain t u ≤ gain u u := by
  unfold gain
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) l)

theorem run_mono : Monotone (fun d => gain d d) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [gain_add]
  exact le_mul_of_one_le_right (gain_pos _ _).le (by norm_num [gain])

theorem fewer_loss (l : j < d) (c : j ≤ i) : gain i j ≤ (2/3)*gain d d := by
  have h := run_mono (show j+1 ≤ d from l)
  dsimp only at h
  rw [gain_add,show gain 1 1 = 3/2 by norm_num [gain]] at h
  linarith only [gain_run c,h]

theorem same_loss (l : d < i) : 2*gain i d ≤ gain d d := by
  have a : (2:ℝ)^(d+1) ≤ 2^i := pow_le_pow_right₀ (by norm_num) l
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (show 0 ≤ (3:ℝ)^d by positivity) (by positivity) a) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [gain,pow_succ]
  field_simp
  exact le_rfl

end
end Midpoints
end ConjectureLab.Collatz
