module

public import ConjectureLab.CollatzQueryTransfer
import Mathlib.Tactic.Positivity

/-!
# Comparison with the response to a single row

A shift in the odd count commutes with both recurrences. In particular
the effect of a correction of order i is zero below degree i.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {j n d i y : ℕ} {f : ℕ → ℝ} {C : ℝ}

def shift (a : Rows) : Rows
  | 0, _ => 0
  | d+1, y => a d y

def atom (i : ℕ) (f : ℕ → ℝ) : Rows := fun d y => if d = i then f y else 0

def mixed (j n : ℕ) := run j n (atom 0 baseRow)

theorem transfer_shift : Function.Commute transfer shift := by
  intro a
  funext d y
  match d with
  | 0 => rfl
  | 1 => simp [transfer,shift,oddRow]
  | _+2 => rfl

theorem pascal_shift : Function.Commute pascal shift := by
  intro a
  funext d y
  match d with
  | 0 => rfl
  | 1 => simp [pascal,shift]
  | _+2 => rfl

theorem run_atom_succ (j n i : ℕ) (f : ℕ → ℝ) :
    run j n (atom (i+1) f) = shift (run j n (atom i f)) := by
  have e : atom (i+1) f = shift (atom i f) := by
    funext d y
    cases d <;> simp [atom,shift]
  rw [e,run,run,(pascal_shift.iterate_left n).eq,(transfer_shift.iterate_left j).eq]

theorem run_atom_lt (h : d < i) (j n : ℕ) (f : ℕ → ℝ) (y : ℕ) :
    run j n (atom i f) d y = 0 := by
  induction i generalizing d with
  | zero => omega
  | succ i ih =>
    rw [run_atom_succ]
    cases d with
    | zero => rfl
    | succ d => exact ih (by omega)

theorem run_atom_add (j n i d y : ℕ) (f : ℕ → ℝ) :
    run j n (atom i f) (d+i) y = run j n (atom 0 f) d y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run_atom_succ,Nat.add_succ,shift,ih]

theorem run_atom_le (z : ∀ y, 3 ∣ y → f y = 0) (b : ∀ y, |f y| ≤ C)
    (j n i d y : ℕ) :
    |run j n (atom i f) (d+i) y| ≤ C * mixed j n d y := by
  have a : Dominates C (atom 0 f) (atom 0 baseRow) := by
    intro k x
    by_cases e : k=0
    · rw [e,atom,atom,ite_eq_left rfl,ite_eq_left rfl,baseRow]
      split
      · simp [z _ (by assumption)]
      simpa only [mul_one] using b x
    simp [atom,e]
  rw [run_atom_add]
  exact a.run_le j n d y

theorem mixed_pascal (n d y : ℕ) :
    mixed 0 n d y = (n.choose d:ℝ) * baseRow y := by
  unfold mixed
  induction n generalizing d with
  | zero => cases d <;> simp [run,atom]
  | succ n ih =>
    rw [run_next]
    cases d with
    | zero => rw [pascal,ih,Nat.choose_zero_right,Nat.choose_zero_right]
    | succ d => rw [pascal,ih,ih,Nat.choose_succ_succ',Nat.cast_add,add_mul,add_comm]

theorem mixed_unit (u : ¬3 ∣ y) (n d : ℕ) : mixed 0 n d y = n.choose d := by
  simp [mixed_pascal,baseRow,u]

theorem mixed_null (a : 3 ∣ y) (j n d : ℕ) : mixed j n d y = 0 := by
  induction j generalizing y d with
  | zero => simp [mixed_pascal,baseRow,a]
  | succ j ih =>
    have e : mixed (j+1) n = transfer (mixed j n) := run_first _ _ _
    rw [e]
    cases d with
    | zero => exact ih (by omega) _
    | succ d =>
      rw [transfer,ih (show 3 ∣ 2*y by omega),oddRow,ite_eq_right (by omega),add_zero]

theorem mixed_base (j n y : ℕ) : mixed j n 0 y = baseRow y := by
  induction j generalizing y with
  | zero => simp [mixed_pascal]
  | succ j ih =>
    have e : mixed (j+1) n = transfer (mixed j n) := run_first _ _ _
    rw [e,transfer,ih,base_double]

end
end ConjectureLab.Collatz.Census
