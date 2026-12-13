module

public import ConjectureLab.CollatzMidpointTolerance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Geometric sums over the least tolerances

The exponent in the count allows every nonnegative base q with
2^19 q^20 < 1. The tail estimate is by tolerance, with no ordering
assumption on the radii.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

variable {q : ℝ} {S : Finset ℕ}

def scale (x : ℝ) := x ^ (19/20 : ℝ)

theorem scale_pow {x : ℝ} (hx : 0 ≤ x) : (scale x)^20 = x^19 := by
  rw [scale,← Real.rpow_mul_natCast hx,show (19/20:ℝ)*(↑(20:ℕ)) = ↑(19:ℕ) by norm_num,
    Real.rpow_natCast]

theorem scale_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scale x :=
  Real.rpow_nonneg hx _

theorem scale_bound (h : 2^19*q^20 < 1) : scale 2*q < 1 := by
  by_contra! l
  have a := one_le_pow₀ l (n := 20)
  rw [mul_pow,scale_pow (by norm_num : (0:ℝ) ≤ 2)] at a
  exact h.not_ge a

theorem delay_level (pn : 0 < n) (inj : InjectiveOrbit n) (h : 1 ≤ (B:ℝ)*survival n)
    (a : ∀ j ∈ S, delay n j = k) (pq : 0 ≤ q) :
    ∑ j ∈ S, q^delay n j ≤ 12*scale B*(scale 2*q)^k := by
  have c := delay_count pn inj h (k := k) (S := S) fun j hj => (a j hj).le
  have b : (S.card:ℝ)^20 ≤ 12^20*((2:ℝ)^k*B)^19 := by exact_mod_cast c
  have le : (S.card:ℝ) ≤ 12*scale B*(scale 2)^k := by
    apply le_of_pow_le_pow_left₀ (by decide : 20 ≠ 0)
      (mul_nonneg (mul_nonneg (by norm_num) (scale_nonneg (by positivity)))
        (pow_nonneg (scale_nonneg (by norm_num)) _))
    rw [mul_pow,mul_pow,scale_pow (by positivity : (0:ℝ) ≤ B),
      ← pow_mul,mul_comm k,pow_mul,scale_pow (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_pow ((2:ℝ)^k),← pow_mul,mul_comm k,pow_mul] at b
    simpa only [mul_comm,mul_assoc,mul_left_comm] using b
  rw [sum_congr rfl (show ∀ j ∈ S, q^delay n j = q^k from
    fun j hj => by rw [a j hj]),sum_const,nsmul_eq_mul,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right le (by positivity)

theorem series_tail (pn : 0 < n) (inj : InjectiveOrbit n) (h : 1 ≤ (B:ℝ)*survival n)
    (pq : 0 ≤ q) (l : 2^19*q^20 < 1) (a : ∀ j ∈ S, k ≤ delay n j) :
    ∑ j ∈ S, q^delay n j ≤ 12*scale B*(scale 2*q)^k/(1-scale 2*q) := by
  have r := scale_bound l
  have d : 0 < 1-scale 2*q := by linarith
  have p := scale_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have b := scale_nonneg (by positivity : (0:ℝ) ≤ B)
  suffices ∀ L : ℕ, ∀ U : Finset ℕ, ∀ i, (∀ j ∈ U, i ≤ delay n j) →
      (∀ j ∈ U, delay n j < i+L) →
      ∑ j ∈ U, q^delay n j ≤ 12*scale B*(scale 2*q)^i/(1-scale 2*q) from
    this (S.sup (delay n)+1) S k a (fun j hj => by
      have := le_sup (f := delay n) hj
      omega)
  intro L
  induction L with
  | zero =>
    intro U i low high
    rw [show U = ∅ from eq_empty_of_forall_notMem fun j hj => by
      have := low j hj
      have := high j hj
      omega,sum_empty]
    positivity
  | succ L ih =>
    intro U i low high
    let f := fun j => delay n j = i
    have top := delay_level pn inj h (S := U.filter f) (k := i)
      (fun _ hj => (mem_filter.mp hj).2) pq
    have rest := ih (U.filter fun j => ¬f j) (i+1) (fun j hj => by
      obtain ⟨m,v⟩ := mem_filter.mp hj
      have := low j m
      dsimp [f] at v
      omega) (fun j hj => by
        have := high j (mem_filter.mp hj).1
        omega)
    rw [← sum_filter_add_sum_filter_not U f]
    apply (add_le_add top rest).trans_eq
    rw [pow_succ]
    field_simp
    ring

end
end Midpoints
end ConjectureLab.Collatz
