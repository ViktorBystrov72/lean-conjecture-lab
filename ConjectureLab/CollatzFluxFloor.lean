module

public import ConjectureLab.CollatzFluxCrestLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantitative lower bounds for arbitrary first visits

Read a first-visit path backwards. One vertex per remaining
time suffices to apply the reciprocal tail estimate, uniformly
in the length and without assuming escape.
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

theorem first_charges (a : First y t x)
    (low : ∀ i < t, 32^k ≤ orbit shortcut i x) :
    ∑ i ∈ range t, (1:ℝ)/((orbit shortcut i x:ℝ)+1) ≤ 1300*(243/256:ℝ)^k := by
  let X (j : ℕ) := if j ≤ t then orbit shortcut (t-j) x else 32^(j+1)
  have p : SparseTrace X := by
    refine first_sparse (y := y) (L := id) strictMono_id (fun i => ?_)
    by_cases b : i ≤ t
    · left
      rw [show X i = orbit shortcut (t-i) x by simp [X,b]]
      have v := a.shift (Nat.sub_le t i)
      rwa [show t-(t-i) = id i by change t-(t-i) = i; omega] at v
    right
    simp [X,b]
  let f (i : ℕ) := t-i
  have g (i : ℕ) (m : i ∈ range t) : X (f i) = orbit shortcut i x := by
    rw [show X (f i) = orbit shortcut (t-(t-i)) x by simp [X,f]]
    have l := mem_range.mp m
    rw [show t-(t-i) = i by omega]
  have j : Set.InjOn f ↑(range t) := by
    intro i h z m e
    have b := mem_range.mp h
    have c := mem_range.mp m
    change t-i = t-z at e
    omega
  have b : ∀ i ∈ (range t).image f, 32^k ≤ X i := by
    intro i m
    obtain ⟨l,h,rfl⟩ := mem_image.mp m
    rw [g _ h]
    exact low _ (mem_range.mp h)
  have q := p.reciprocal_tail _ b
  rw [sum_image j] at q
  exact le_trans (le_of_eq (sum_congr rfl fun i m => by rw [g i m])) q

theorem carried_lower (a : First y t x) (px : 0 < x)
    (low : ∀ i < t, 32^k ≤ orbit shortcut i x) :
    (1/(((x:ℝ)+1)*Real.exp (1300*(243/256:ℝ)^k)))^2 ≤ carried t x := by
  have u := (adjusted_exp_bound t x).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (first_charges a low)) (by positivity))
  have v := one_div_le_one_div_of_le (adjusted_pos _ _) u
  apply (pow_le_pow_left₀ (by positivity) v 2).trans
  have p := shortcut_positive px t
  rw [one_div,adjusted,inv_div,carried,Peaks.slope,InverseMass.gain,supply]
  field_simp
  nlinarith

end
end Flux
end ConjectureLab.Collatz
