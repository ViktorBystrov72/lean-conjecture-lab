module

public import ConjectureLab.CollatzRoundBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer certificate for the total mean correction
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

/-- Lower endpoints in units of 1/216, with 216 points per octave. -/
def node (i : ℕ) := 2^(i/216+1)*(216+i%216)

/-- A proposed lower grid point for the odd inverse. The checker
verifies its range and its height, so this choice need not be optimal. -/
def child (i : ℕ) :=
  let b := max 432 ((2 * node i - 216)/3)
  let j := i/216
  let a := if b < 2^(j+1)*216 then j-1 else j
  a*216 + (b / 2^(a+1) - 216)

/-- Costs are in millionths. Above the grid use the analytic potential. -/
def top (i : ℕ) := 27*216*1000000/(4*(node i+216))+1

def up (p : ℕ → ℕ) (i : ℕ) :=
  if i+216 < 1728 then p (i+216) else top i

def valid (p : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (node (i+216) = 2*node i ∧ child i < 1728 ∧
    3*node (child i) ≤ max 1296 (2*node i - 216) ∧
    648*(up p i + p (child i)) + 1000000*(1512-2*node i) ≤ 1296*p i)

def check (p : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => valid p n && check p n

theorem checked {p : ℕ → ℕ} {n : ℕ} (h : check p n = true) {i : ℕ} (l : i < n) :
    valid p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check,Bool.and_eq_true] at h
    by_cases a : i=n
    · exact a.symm ▸ h.1
    exact ih h.2 (by omega)

theorem child_bound {r : ℝ} {i j : ℕ}
    (a : 3*node j ≤ max 1296 (2*node i - 216))
    (b : (node i : ℝ) ≤ 216*r) : (node j : ℝ) ≤ 216*back r := by
  rcases le_max_iff.mp a with h|h
  · have e : 3*(node j : ℝ) ≤ 1296 := by exact_mod_cast h
    linarith only [e,back_floor r]
  by_cases u : 216 ≤ 2*node i
  · have e : 3*(node j : ℝ) + 216 ≤ 2*(node i : ℝ) := by
      exact_mod_cast (show 3*node j+216 ≤ 2*node i by omega)
    linarith only [e,b,show (2*r-1)/3 ≤ back r from le_max_right _ _]
  have e : node j = 0 := by omega
  rw [e,Nat.cast_zero]
  linarith only [back_floor r]

theorem charge_bound {r : ℝ} {i : ℕ} (a : (node i : ℝ) ≤ 216*r) :
    648*charge r ≤ (↑(1512-2*node i : ℕ) : ℝ) := by
  have p : (1512:ℝ) ≤ 2*node i+(↑(1512-2*node i : ℕ) : ℝ) := by
    exact_mod_cast (show 1512 ≤ 2*node i+(1512-2*node i) by omega)
  rw [charge,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 648),mul_zero]
  exact max_le (by positivity) (by linarith only [p,a])

theorem top_bound (i : ℕ) {r : ℝ} (h : 2 ≤ r) (a : (node i : ℝ) ≤ 216*r) :
    1000000*potential (2*r) ≤ (top i : ℝ) := by
  have b : 27*216*1000000 ≤ 4*(node i+216)*top i := by
    rw [top,Nat.mul_succ (4*(node i+216))]
    have := Nat.div_add_mod (27*216*1000000) (4*(node i+216))
    have := Nat.mod_lt (27*216*1000000) (show 0 < 4*(node i+216) by omega)
    omega
  have s : 27*216*1000000 ≤ 4*((node i : ℝ)+216)*top i := by exact_mod_cast b
  rw [potential,← mul_div_assoc,div_le_iff₀ (by linarith only [h])]
  linarith only [s,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) (top i))]

end
end ConjectureLab.Collatz.Rounding
