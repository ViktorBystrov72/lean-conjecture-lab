module

public import ConjectureLab.CollatzLatePartners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates far along an escaping orbit

For paths staying above a sufficiently large floor, F grows like
multiplication by three with arbitrarily small relative error, uniform
in the number of iterates. This controls every synchronized partner.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m t k x y L : ℕ}

private theorem exp_ratio {l z s : ℝ} (hl : 0 ≤ l) (hz : 2*l ≤ z)
    (small : 2*(l+1)*s ≤ 1) :
    l*((z+1)*Real.exp s) ≤ (l+1)*z := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-s))
  rw [mul_assoc l,mul_assoc (z+1),← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s))
    (show 0 ≤ l+1 by positivity)
  have b : 2*l+1 ≤ 2*((l+1)*Real.exp (-s)) := by linarith only [a,small]
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ z by linarith)
  linarith only [c,hz]

/-- All the bounds hold for all iteration depths at once, on every
nonrepeating orbit above a single floor. -/
theorem uniform_growth (L : ℕ) :
    ∃ B : ℕ, ∀ x : ℕ, InjectiveOrbit x → (∀ i, B ≤ orbit shortcut i x) →
      ∀ d : ℕ, L*orbit grow d x ≤ (L+1)*(3^d*x) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 243/256 by norm_num) (by norm_num)
  obtain ⟨q,hq⟩ := (h.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/(2600*(L+1:ℝ)) by positivity))).exists
  change (243/256:ℝ)^q < 1/(2600*(L+1:ℝ)) at hq
  rw [lt_div_iff₀ (by positivity)] at hq
  refine ⟨32^q+2*L,fun x inj low d => ?_⟩
  have base : 32^q+2*L ≤ x := low 0
  have po : 0 < (32:ℕ)^q := by positivity
  have px : 0 < x := by omega
  obtain ⟨t,r⟩ := odd_clock px d
  subst d
  have s := orbit_reciprocal_tail (d := q) inj (range t) (fun i _ =>
    (Nat.le_add_right _ _).trans (low i))
  have b := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2*(L+1:ℝ) by positivity)
  have a := mul_le_mul_of_nonneg_left ((height_bounds px t).1.trans
    (adjusted_exp_bound t x)) (Nat.cast_nonneg (α := ℝ) L)
  have p : 2*(L:ℝ) ≤ x := by exact_mod_cast (by omega : 2*L ≤ x)
  have u := a.trans (exp_ratio (Nat.cast_nonneg _) p (by linarith only [b,hq]))
  rw [height,← mul_div_assoc,div_le_iff₀ (by positivity)] at u
  rw [restore]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [u]

/-- After some time, dividing out any possible initial halvings
gives an approximation to the current state on the corresponding scale. -/
theorem late_ratio (pn : 0 < n) (inj : InjectiveOrbit n) (L : ℕ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ k x, Same (orbit shortcut t n) (2^k*x) →
      L*orbit shortcut t n ≤ (L+1)*(2^k*x) ∧
      L*(2^k*x) ≤ (L+1)*orbit shortcut t n := by
  obtain ⟨B,h⟩ := uniform_growth L
  obtain ⟨T,b⟩ := late_floor inj B
  refine ⟨T,fun t ht k x c => ?_⟩
  have a := c.ahead pn
  have g := h x (a.injective inj) (b (t+k) (by omega) x a)
  have f := h _ (inj.tail t) (b t ht _ ⟨0,rfl⟩)
  obtain ⟨d,e⟩ := c
  rw [grow_scale] at e
  have le := Nat.mul_le_mul_left (2^k) (g d)
  have lo := Nat.mul_le_mul_left L (grow_lower (orbit shortcut t n) d)
  rw [e] at lo
  have hi := Nat.mul_le_mul_left L (Nat.mul_le_mul_left (2^k) (grow_lower x d))
  rw [← e] at hi
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^d by positivity)
    linarith only [lo,le]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^d by positivity)
    linarith only [hi.trans (f d)]

end
end Savings
end ConjectureLab.Collatz
