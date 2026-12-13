module

public import ConjectureLab.CollatzMixedSuffix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Encoding a pair of inverse slopes

The time of the suffix and the intermediate value modulo powers
of two and three determine the original endpoint. At a fixed
suffix the fractional product separates into two weights.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

abbrev Code := Σ _ : ℕ, ℕ × ℕ

def codes (i d : ℕ) : Finset Code :=
  (range (Frontier.worst (d+i)+1)).sigma fun t => starts i t ×ˢ units d

def Fits (i d y : ℕ) (c : Code) : Prop :=
  ∃ z, Suffix i d y c.1 z ∧ z%2^c.1 = c.2.1 ∧ z%3^d = c.2.2

theorem fits_exists (pi : 0 < i) (pd : 0 < d) (a : y ∈ units (d+i)) :
    ∃ c ∈ codes i d, Fits i d y c := by
  obtain ⟨t,z,q⟩ := suffix_exists pi pd a
  exact ⟨⟨t,z%2^t,z%3^d⟩,mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le q.length),
    mem_product.mpr ⟨q.binary,reduce_unit pd q.unit⟩⟩,z,q,rfl,rfl⟩

theorem Fits.unique {c : Code} (p : Fits i d y c) (q : Fits i d x c) : y = x := by
  obtain ⟨_,a,e,g⟩ := p
  obtain ⟨_,b,f,h⟩ := q
  exact a.same b (e.trans f.symm) (g.trans h.symm)

theorem ratio_time (h : Partners.Path t i z y) :
    best y i = gain t i * (2:ℝ)^(t-cost i y) := by
  conv_rhs => rw [gain,show t = (t-cost i y)+cost i y from
    (Nat.sub_add_cancel (cost_le h)).symm]
  rw [pow_add,Nat.add_sub_cancel,best,gain]
  field_simp

def weight (i d : ℕ) (c : Code) : ℝ :=
  gain c.1 i ^ 2 * factor c.1 (cost i (orbit shortcut c.1 c.2.1)) *
    rootWeight (best c.2.2 d)

theorem weight_nonneg (i d : ℕ) (c : Code) : 0 ≤ weight i d c := by
  unfold weight rootWeight
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (factor_pos _ _).le)
    (mul_nonneg (best_pos _ _).le (Real.sqrt_nonneg _))

theorem Fits.product {c : Code} (p : Fits i d y c) (pi : 0 < i) (pd : 0 < d) :
    Real.sqrt (best y i) * rootWeight (best y (d+i)) = weight i d c := by
  obtain ⟨z,s,e,h⟩ := p
  rw [weight,← e,← h,s.cost_eq pi,reduce_best pd s.unit,s.split,ratio_time s.path,
    factor,rootWeight,rootWeight, Real.sqrt_mul (gain_pos _ _).le,
    Real.sqrt_mul (best_pos _ _).le]
  have a := Real.mul_self_sqrt (gain_pos c.1 i).le
  linear_combination best z d * gain c.1 i * Real.sqrt (best z d) *
    Real.sqrt ((2:ℝ)^(c.1-cost i y)) * a

end
end MixedSlopes
end ConjectureLab.Collatz
