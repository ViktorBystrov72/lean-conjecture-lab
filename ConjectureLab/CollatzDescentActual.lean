module

public import ConjectureLab.CollatzDescentGrouping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The convergence region for actual relative minima

At a positive integer x, use all shortcut times from zero
through floor(log₂ x). Neither the starting weight exponent
nor the exponent of the relative minimum is restricted in sign.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def relative (k x : ℕ) : ℝ := valley k x / (x:ℝ)

def ratio (x : ℕ) := relative (Nat.log 2 x) x

def moment (q : ℝ) (x : ℕ) := (ratio x)^q

theorem relative_bounds (h : 2^k ≤ x) :
    low k x ≤ relative k x ∧ relative k x ≤ 4/3 * low k x := by
  have l : 0 < x := (Nat.two_pow_pos _).trans_le h
  have b : (0:ℝ) < x := by positivity
  rw [relative,le_div_iff₀ b,div_le_iff₀ b,mul_assoc]
  exact ⟨valley_floor _ _,valley_mul h⟩

theorem ratio_block (h : x < 2^k) :
    low k x ≤ ratio (2^k+x) ∧ ratio (2^k+x) ≤ 4/3 * low k x := by
  rw [ratio,side_log h]
  have e : low k (2^k+x) = low k x := by simpa using low_lift k x 1
  rw [← e]
  exact relative_bounds (Nat.le_add_right _ _)

theorem moment_nonneg (q : ℝ) (x : ℕ) : 0 ≤ moment q x := by
  unfold moment ratio relative
  positivity

theorem moment_bounds (q : ℝ) (k : ℕ) :
    block (moment q) k ≤ 2^|q| * mass q k ∧
    mass q k ≤ 2^|q| * block (moment q) k := by
  rw [block,mass,total,mul_sum,mul_sum]
  have both (i : ℕ) (b : i ∈ range (2^k)) :
      0 < ratio (2^k+i) ∧ low k i ≤ 2*ratio (2^k+i) ∧ ratio (2^k+i) ≤ 2*low k i := by
    obtain ⟨p,l⟩ := ratio_block (mem_range.mp b)
    have a := low_pos k i
    exact ⟨a.trans_le p,by linarith,by linarith⟩
  constructor
  · refine sum_le_sum fun i b => ?_
    obtain ⟨p,u,v⟩ := both i b
    exact power_change p v u q
  refine sum_le_sum fun i b => ?_
  obtain ⟨_,u,v⟩ := both i b
  exact power_change (low_pos _ _) u v q

theorem moment_iff (q a : ℝ) :
    Summable (weight a (moment q)) ↔ Region q (2^a) :=
  (compare_iff a (moment_nonneg q) (g := mass q) (fun k => (mass_pos q k).le)
    (fun k => (moment_bounds q k).1) (fun k => (moment_bounds q k).2)).trans
      (cost_iff (by positivity) q)

theorem base_iff : rate ≤ 2^a ↔ exponent ≤ a := by
  rw [← base_eq]
  exact Real.rpow_le_rpow_left_iff (by norm_num)

theorem moment_right (h : critical < q) (a : ℝ) :
    Summable (weight a (moment q)) ↔ exponent ≤ a := by
  rw [moment_iff,region_right h,base_iff]

end
end Descent
end ConjectureLab.Collatz
