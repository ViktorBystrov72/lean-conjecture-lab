module

public import ConjectureLab.CollatzFluxExcursions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Binary lifting after the initial Mersenne run

For an even exponent 2i, three halvings after the run give
(9^i-1)/8. On every block of length 2^m in i, these states
cover every residue modulo 2^m.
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

def launch (i : ℕ) := (9^i-1)/8

theorem launch_eq (i : ℕ) : 9^i = 8 * launch i + 1 := by
  have a : 9^i % 8 = 1 := by rw [Nat.pow_mod]; simp
  have p : 0 < 9^i := Nat.pow_pos (by decide)
  unfold launch
  omega

theorem nine_lift (m : ℕ) : ∃ z : ℕ, 9^(2^m) = 1 + 8 * 2^m * (1+2*z) := by
  induction m with
  | zero => exact ⟨0,rfl⟩
  | succ m ih =>
    obtain ⟨z,e⟩ := ih
    refine ⟨z+2*2^m*(1+2*z)^2,?_⟩
    rw [pow_succ,pow_mul,e]
    ring

theorem launch_shift (i m : ℕ) :
    ∃ z : ℕ, launch (i+2^m) = launch i + 2^m * (1+2*z) := by
  obtain ⟨z,e⟩ := nine_lift m
  refine ⟨4 * launch i + 9^i*z,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  apply Nat.add_right_cancel (m := 1)
  rw [← launch_eq,pow_add,e,launch_eq i]
  ring

theorem launch_hit (b m s : ℕ) :
    ∃ i ∈ Ico b (b+2^m), 2^m ∣ launch i + s := by
  induction m with
  | zero => exact ⟨b,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨i,l,t,r⟩ := ih
    rw [mem_Ico] at l
    rw [pow_succ]
    by_cases h : t%2 = 0
    · refine ⟨i,mem_Ico.mpr (by omega),t/2,?_⟩
      rw [r,mul_assoc,show 2*(t/2) = t by omega]
    obtain ⟨z,a⟩ := launch_shift i m
    refine ⟨i+2^m,mem_Ico.mpr (by omega),t/2+1+z,?_⟩
    rw [a,add_right_comm,r,← mul_add,mul_assoc]
    congr 1
    omega

theorem launch_covers (b m : ℕ) (r : ℕ) (p : r < 2^m) :
    ∃ i ∈ Ico b (b+2^m), launch i % 2^m = r := by
  obtain ⟨i,l,t,a⟩ := launch_hit b m (2^m-r)
  have pos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,mul_zero] at a
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.mul_succ] at a
  refine ⟨i,l,?_⟩
  rw [show launch i = r + 2^m*t by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p]

end
end Flux
end ConjectureLab.Collatz
