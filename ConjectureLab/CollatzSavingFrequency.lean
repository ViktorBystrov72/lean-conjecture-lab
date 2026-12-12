module

public import ConjectureLab.CollatzSavingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How often a saving fails at a prescribed depth

For all sufficiently large s, the fraction of failures on every
interval of 2^(839s) consecutive inputs is at most (1679/1680)^s.
The endpoint of the interval can depend on the depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {d k t n s B : ℕ}

/-- Failure with a sufficient time budget forces an excess of odd
inputs in that budget. -/
theorem excess (hd : 0 < d) (room : worst d + k ≤ t) (h : ¬Can d k n) :
    d < oddSteps t n := by
  by_contra! le
  have pn : 0 < n := by
    by_contra! l
    exact h ((show n = 0 by omega).symm ▸ all_zero d k)
  exact h (enough pn hd ((Nat.pow_dvd_pow 2 room).trans (divisible le)))

private def weight (t j : ℕ) := 420^j * 419^(t-j)

private theorem total_weight (t : ℕ) :
    ∑ n ∈ range (2^t), weight t (oddSteps t n) = 839^t := by
  have inside : ∀ n ∈ range (2^t), oddSteps t n ∈ range (t+1) :=
    fun n _ => mem_range.mpr (Nat.lt_succ_of_le (oddSteps_le t n))
  rw [← sum_fiberwise_of_maps_to' inside (weight t),show (839:ℕ)=420+419 by decide,add_pow]
  apply sum_congr rfl
  intro i _
  rw [sum_const,smul_eq_mul,parity_classes,mul_comm]
  rfl

private theorem weight_mono {i j : ℕ} (l : i ≤ j) (h : j ≤ t) :
    weight t i ≤ weight t j := by
  unfold weight
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show t-i=u+(t-(i+u)) by omega,pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) u))

private theorem heavy (U : Finset ℕ) (inside : ∀ n ∈ U, B ≤ n ∧ n < B+2^t)
    (high : ∀ n ∈ U, d ≤ oddSteps t n) : U.card * weight t d ≤ 839^t := by
  let f (n : ℕ) := n%2^t
  have sep (x : ℕ) (hx : x ∈ U) (y : ℕ) (hy : y ∈ U) (lt : x < y) : f x ≠ f y := by
    intro eq
    have dv := (Nat.modEq_iff_dvd' lt.le).mp (show x ≡ y [MOD 2^t] from eq)
    have := Nat.le_of_dvd (by omega : 0 < y-x) dv
    have := inside x hx
    have := inside y hy
    omega
  have inj : Set.InjOn f ↑U := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt | same | gt
    · exact (sep x hx y hy lt eq).elim
    · exact same
    exact (sep y hy x hx gt eq.symm).elim
  rw [← total_weight]
  calc
    _ = ∑ _n ∈ U, weight t d := by simp
    _ ≤ ∑ r ∈ U.image f, weight t (oddSteps t r) := by
      rw [sum_image inj]
      apply sum_le_sum
      intro x hx
      rw [show oddSteps t (f x) = oddSteps t x from (shortcut_digit_split t x).1]
      exact weight_mono (high x hx) (oddSteps_le t x)
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

set_option exponentiation.threshold 1000 in
private theorem rate (s : ℕ) :
    1680^s * 839^(839*s) ≤ 1679^s * 2^(839*s) * weight (839*s) (420*s) := by
  have a : 1680*839^839 ≤ 1679*2^839*(420^420*419^419) := by decide +kernel
  have b := Nat.pow_le_pow_left a s
  rw [mul_pow,mul_pow,mul_pow,mul_pow] at b
  unfold weight
  rw [show 839*s-420*s=419*s by omega,pow_mul,pow_mul,pow_mul,pow_mul]
  exact b

/-- This bound holds for any selected set of failures in the interval.
The threshold for s is independent of the interval. -/
theorem few_failures :
    ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S, ∀ B : ℕ, ∀ U : Finset ℕ,
      (∀ n ∈ U, B ≤ n ∧ n < B+2^(839*s)) →
      (∀ n ∈ U, ¬Pass s n) →
      1680^s * U.card ≤ 1679^s * 2^(839*s) := by
  obtain ⟨S,p,c⟩ := coverage
  refine ⟨S,p,fun s hs B U inside bad => ?_⟩
  have a := c (420*s) (by omega)
  have room : worst (420*s) + s ≤ 839*s := by omega
  have b := heavy (d := 420*s) U inside
    (fun n hn => (excess (by omega) room (bad n hn)).le)
  have l := (Nat.mul_le_mul_left (1680^s) b).trans (rate s)
  rw [← mul_assoc] at l
  exact Nat.le_of_mul_le_mul_right l (by unfold weight; positivity)

end
end Savings
end ConjectureLab.Collatz
