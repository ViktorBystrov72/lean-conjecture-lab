module

public import ConjectureLab.CollatzFluxPermutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A prescribed second odd run

Choosing i from 1 through 2^m suffices to force a second
run of at least m odd inputs. The identity keeps the additive
terms of both runs, including the three intermediate divisions.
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

def summit (i m : ℕ) := orbit shortcut (2*i+3+m) (seed i)

theorem summit_eq (h : 2^m ∣ launch i + 1) :
    8*2^m*(summit i m+1) = 3^m*(3^(2*i)+7) := by
  rw [summit,shortcut_orbit_add,(to_launch i).1,mul_assoc,shortcut_odd_run h,
    pow_mul,show 3^2 = 9 by rfl,launch_eq]
  ring

theorem summit_ge (h : 2^m ∣ launch i + 1) (p : 0 < m) :
    (3/2:ℝ)^m * 3^(2*i) < 8 * (summit i m:ℝ) := by
  have a : 8*(2:ℝ)^m*((summit i m:ℝ)+1) = 3^m*(3^(2*i)+7) := by
    exact_mod_cast summit_eq h
  have b : (3/2:ℝ)^1 ≤ (3/2:ℝ)^m := pow_le_pow_right₀ (by norm_num) p
  rw [pow_one,div_pow,le_div_iff₀ (by positivity)] at b
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [a,b,show (0:ℝ) < 2^m by positivity]

theorem second_run (m : ℕ) :
    ∃ i, 0 < i ∧ i ≤ 2^m ∧ 2^m ∣ launch i + 1 := by
  obtain ⟨i,l,h⟩ := launch_hit 1 m 1
  rw [mem_Ico] at l
  exact ⟨i,l.1,by omega,h⟩

theorem index_large (h : 2^m ∣ launch i + 1) : m ≤ 4*i := by
  have a := Nat.le_of_dvd (Nat.succ_pos _) h
  have b : 9^i ≤ 2^(4*i) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have c : 2^m ≤ 2^(4*i) := a.trans (le_trans (by rw [launch_eq]; omega) b)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

theorem seed_large (i : ℕ) : 2*i ≤ seed i := by
  have a := seed_add i
  have b : 2*i < 2^(2*i) := Nat.lt_two_pow_self
  omega

theorem tall (n m : ℕ) (l : 2*n < m) :
    ∃ i, n < seed i ∧ 0 < i ∧ i ≤ 2^m ∧
      (3/2:ℝ)^m * 3^(2*i) < 8 * (summit i m:ℝ) := by
  obtain ⟨i,p,b,h⟩ := second_run m
  have q := index_large h
  have j := seed_large i
  exact ⟨i,by omega,p,b,summit_ge h (by omega)⟩

end
end Flux
end ConjectureLab.Collatz
