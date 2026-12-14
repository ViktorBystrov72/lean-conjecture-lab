module

public import ConjectureLab.CollatzQueryCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two commuting recurrences

The weighted inverse recurrence can be replaced one step at a time
by Pascal's recurrence. Both preserve pointwise domination.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

abbrev Rows := ℕ → ℕ → ℝ

variable {j n d y : ℕ} {a b : Rows} {C : ℝ}

def transfer (a : Rows) : Rows
  | 0, y => a 0 (2*y)
  | d+1, y => a (d+1) (2*y) + oddRow (a d) y

def pascal (a : Rows) : Rows
  | 0, y => a 0 y
  | d+1, y => a (d+1) y + a d y

def run (j n : ℕ) (a : Rows) : Rows := transfer^[j] (pascal^[n] a)

theorem transfer_add (a b : Rows) : transfer (a+b) = transfer a + transfer b := by
  funext d y
  cases d with
  | zero => rfl
  | succ d =>
    simp only [transfer,Pi.add_apply,oddRow]
    split <;> ring

theorem pascal_add (a b : Rows) : pascal (a+b) = pascal a + pascal b := by
  funext d y
  cases d with
  | zero => rfl
  | succ d => simp only [pascal,Pi.add_apply]; ring

theorem commute : Function.Commute transfer pascal := by
  intro a
  funext d y
  match d with
  | 0 => rfl
  | 1 => simp only [pascal,transfer,oddRow]; ring
  | d+2 =>
    simp only [transfer,pascal,oddRow]
    split <;> ring

theorem run_first (j n : ℕ) (a : Rows) :
    run (j+1) n a = transfer (run j n a) := Function.iterate_succ_apply' _ _ _

theorem run_next (n : ℕ) (a : Rows) : run 0 (n+1) a = pascal (run 0 n a) :=
  Function.iterate_succ_apply' _ _ _

theorem run_transfer (j n : ℕ) (a : Rows) :
    run j n (transfer a) = run (j+1) n a := by
  rw [run,run,← (commute.iterate_right n).eq a,Function.iterate_succ_apply]

theorem run_pascal (j n : ℕ) (a : Rows) : run j n (pascal a) = run j (n+1) a := rfl

theorem run_add (j n : ℕ) (a b : Rows) : run j n (a+b) = run j n a + run j n b := by
  induction j with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => rw [run_next,run_next,run_next,ih,pascal_add]
  | succ j ih => rw [run_first,run_first,run_first,ih,transfer_add]

theorem run_sub (j n : ℕ) (a b : Rows) : run j n (a-b) = run j n a - run j n b := by
  rw [eq_sub_iff_add_eq,← run_add,sub_add_cancel]

def Dominates (C : ℝ) (a b : Rows) : Prop := ∀ d y, |a d y| ≤ C * b d y

theorem Dominates.transfer_step (h : Dominates C a b) :
    Dominates C (transfer a) (transfer b) := by
  intro d y
  cases d with
  | zero => exact h 0 _
  | succ d =>
    rw [transfer,transfer,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (h _ _) ?_)
    unfold oddRow
    split
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (h _ _) (by norm_num)
    simp

theorem Dominates.pascal_step (h : Dominates C a b) :
    Dominates C (pascal a) (pascal b) := by
  intro d y
  cases d with
  | zero => exact h 0 _
  | succ d =>
    rw [pascal,pascal,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h _ _) (h _ _))

theorem Dominates.run_le (h : Dominates C a b) (j n : ℕ) :
    Dominates C (run j n a) (run j n b) := by
  induction j with
  | zero =>
    induction n with
    | zero => exact h
    | succ n ih => rw [run_next,run_next]; exact ih.pascal_step
  | succ j ih => rw [run_first,run_first]; exact ih.transfer_step

end
end ConjectureLab.Collatz.Census
