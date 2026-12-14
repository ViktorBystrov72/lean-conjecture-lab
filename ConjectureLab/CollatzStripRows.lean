module

public import ConjectureLab.CollatzStripClosing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spacing of the admissible exponents

For each fixed depth, the exponents a for which 2^a z ends in
a run of ternary twos lie in one residue class. The bound on the
sum uses the exact order of two at every ternary precision.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def row (z d v : ℕ) := (range d).filter (fun i => 3^(v+1) ∣ 2^i*z+1)

variable {d v i j : ℕ}

theorem row_gap (a : i ∈ row z d v) (b : j ∈ row z d v) (lt : i < j) :
    period v + i ≤ j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  have l := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp a).2
  have r := Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp b).2
  have e := l.mul_left (2^k)
  rw [mul_zero,mul_add,mul_one,← mul_assoc,← pow_add,add_comm k i] at e
  have h := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (e.trans r.symm)
  have m := Nat.le_of_dvd (show 0 < k by omega) (period_dvd h)
  omega

theorem row_bound (z d v : ℕ) : (row z d v).card ≤ d / period v + 1 := by
  let f := fun i : ℕ => i / period v
  have strict {i j : ℕ} (a : i ∈ row z d v) (b : j ∈ row z d v) (lt : i < j) :
      f i < f j := by
    have g : (period v + i) / period v ≤ j / period v := Nat.div_le_div_right (row_gap a b lt)
    rw [add_comm,Nat.add_div_right _ (period_pos _)] at g
    exact g
  have inj : Set.InjOn f (row z d v : Set ℕ) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt|e|lt
    · exact ((strict hx hy lt).ne eq).elim
    · exact e
    · exact ((strict hy hx lt).ne eq.symm).elim
  have sub : (row z d v).image f ⊆ range (d / period v + 1) := by
    intro i h
    obtain ⟨w,m,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp m).1).le))
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

theorem periods_sum (p d : ℕ) : 4 * (∑ v ∈ range p, d / period v) ≤ 3*d := by
  induction p generalizing d with
  | zero => simp
  | succ p ih =>
    have e (v : ℕ) : d / period (v+1) = d/3 / period v := by
      rw [Nat.div_div_eq_div_mul,period,period,pow_succ,show 2* (3^v*3)=3*(2*3^v) by ring]
    rw [sum_range_succ',show period 0=2 by rfl]
    simp_rw [e]
    have := ih (d/3)
    omega

theorem rows_bound (z p d : ℕ) :
    4 * (∑ v ∈ range p, (row z d v).card) ≤ 4*p + 3*d := by
  have s := sum_le_sum (s := range p) (fun v _ => row_bound z d v)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one] at s
  have := periods_sum p d
  omega

end
end PrefixForest
end ConjectureLab.Collatz
