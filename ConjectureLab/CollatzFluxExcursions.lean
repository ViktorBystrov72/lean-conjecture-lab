module

public import ConjectureLab.CollatzFluxRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Preserving every real exponent in an excursion bound

A power bound on all shortcut heights is equivalent to decay
of the finite tail maxima with the same exponent in the
reciprocal inequality. The constants are explicit.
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

def Scale (α C : ℝ) : Prop :=
  ∀ x : ℕ, 0 < x → ∀ i, (orbit shortcut i x:ℝ) ≤ C * (x:ℝ)^α

def Estimate (α C : ℝ) : Prop :=
  ∀ B : ℕ, ((B:ℝ)+1) * (Real.sqrt (crest B))^α ≤ C

theorem sqrt_le (B : ℕ) : least B * Real.sqrt (crest B) ≤ 1 := by
  have h := (ratio_upper B).trans (sub_le_self _ (by positivity))
  rw [ratio,← Real.sq_sqrt (crest_pos _).le,← mul_pow] at h
  exact le_of_not_gt fun a => h.not_gt (one_lt_pow₀ a (by decide : 2 ≠ 0))

theorem sqrt_ge (B : ℕ) :
    1 ≤ (2*Real.exp 1300) * (least B:ℝ) * Real.sqrt (crest B) := by
  have p : (1:ℝ) ≤ least B := by exact_mod_cast least_pos B
  have a : 1/(((least B:ℝ)+1)*Real.exp 1300) ≤ Real.sqrt (crest B) :=
    (Real.le_sqrt (by positivity) (crest_pos B).le).mpr (universal_lower _)
  have b := (div_le_iff₀ (by positivity)).mp a
  have k := mul_le_mul_of_nonneg_right (show (least B:ℝ)+1 ≤ 2 * least B by
    linarith only [p]) (Real.exp_pos 1300).le
  linarith only [b,mul_le_mul_of_nonneg_right k (Real.sqrt_nonneg (crest B))]

theorem from_scale (p : 0 ≤ α) (q : 0 ≤ β) (h : Scale α β) : Estimate α β := by
  intro B
  obtain ⟨t,w⟩ := least_cross B
  have e : (B:ℝ)+1 ≤ orbit shortcut t (least B) := by exact_mod_cast w.high
  refine (mul_le_mul_of_nonneg_right (e.trans (h _ w.pos t)) (by positivity)).trans ?_
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_of_le_one_right q (Real.rpow_le_one (by positivity) (sqrt_le B) p)

theorem from_estimate (p : 0 ≤ α) (h : Estimate α β) :
    Scale α (β * (2*Real.exp 1300)^α) := by
  intro x px t
  let y := orbit shortcut t x
  have py : 0 < y := shortcut_positive px _
  let B := y-1
  have e : B+1 = y := by unfold B; omega
  have a : Above B x := ⟨px,t,show B < y by omega⟩
  have v : 1 ≤ 2*Real.exp 1300 * x * Real.sqrt (crest B) :=
    (sqrt_ge B).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast a.lower : (least B:ℝ) ≤ x) (by positivity)) (by positivity))
  have m := Real.one_le_rpow v p
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow
    (by positivity : (0:ℝ) ≤ 2*Real.exp 1300) (by positivity : (0:ℝ) ≤ x)] at m
  have f := h B
  rw [← Nat.cast_add_one,e] at f
  change (y:ℝ) ≤ _
  have g := mul_le_mul_of_nonneg_right f
    (by positivity : 0 ≤ (2*Real.exp 1300)^α * (x:ℝ)^α)
  linarith only [g,mul_le_mul_of_nonneg_left m (by positivity : (0:ℝ) ≤ y)]

theorem power_iff (p : 0 ≤ α) :
    (∃ C > 0, Scale α C) ↔ ∃ C > 0, Estimate α C := by
  constructor
  · rintro ⟨C,h,l⟩
    exact ⟨C,h,from_scale p h.le l⟩
  rintro ⟨C,h,l⟩
  exact ⟨_,by positivity,from_estimate p l⟩

end
end Flux
end ConjectureLab.Collatz
