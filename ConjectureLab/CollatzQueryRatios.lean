module

public import ConjectureLab.CollatzQueryTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing the lower degrees to the chosen binomial coefficient
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset

variable {k i d m : ℕ} {r : ℝ}

structure Ratio (k d : ℕ) (r : ℝ) : Prop where
  le : d ≤ k
  nonneg : 0 ≤ r
  bound : (d:ℝ) ≤ r*(k+1-d:ℝ)

theorem Ratio.lower (h : Ratio k d r) (l : i ≤ d) : Ratio k i r := by
  have a : (i:ℝ) ≤ d := by exact_mod_cast l
  exact ⟨l.trans h.le,h.nonneg,a.trans (h.bound.trans
    (mul_le_mul_of_nonneg_left (by linarith only [a]) h.nonneg))⟩

theorem Ratio.prev (h : Ratio k (d+1) r) :
    (k.choose d:ℝ) ≤ r*k.choose (d+1) := by
  have l : d < k := h.le
  have p : 0 < (k:ℝ) - d := sub_pos.mpr (by exact_mod_cast l)
  have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq k d)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub l.le,Nat.cast_add,Nat.cast_one] at e
  have a := h.bound
  rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1-((d:ℝ)+1) = (k:ℝ)-d by ring] at a
  apply le_of_mul_le_mul_right _ p
  rw [← e,mul_assoc r,mul_comm r, mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.trans_eq (mul_comm _ _)) (Nat.cast_nonneg _)

theorem Ratio.shift (h : Ratio k (d+i) r) : (k.choose d:ℝ) ≤ r^i*k.choose (d+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have l := h.lower (show d+i ≤ d+i.succ by omega)
    rw [Nat.add_succ,pow_succ,mul_assoc]
    exact (ih l).trans (mul_le_mul_of_nonneg_left h.prev (pow_nonneg h.nonneg _))

def mass (m : ℕ) (r : ℝ) := ∑ i ∈ range m, budget (i+1)*r^(i+1)

def errorBound (k m : ℕ) (r : ℝ) := 4*mass m r + 8*k*budget m*r^(m+1)

theorem mass_zero (r : ℝ) : mass 0 r = 0 := by simp [mass]

theorem mass_next (m : ℕ) (r : ℝ) :
    mass (m+1) r = mass m r + budget (m+1)*r^(m+1) := sum_range_succ _ _

theorem mass_nonneg (a : 0 ≤ r) (m : ℕ) : 0 ≤ mass m r :=
  sum_nonneg fun _ _ => mul_nonneg (budget_pos _).le (pow_nonneg a _)

theorem error_nonneg (a : 0 ≤ r) (k m : ℕ) : 0 ≤ errorBound k m r :=
  add_nonneg (mul_nonneg (by norm_num) (mass_nonneg a _))
    (mul_nonneg (mul_nonneg (by positivity) (budget_pos _).le) (pow_nonneg a _))

end
end ConjectureLab.Collatz.Census
