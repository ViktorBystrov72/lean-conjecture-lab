module

public import ConjectureLab.CollatzInversePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An inverse clock strictly below two

For every sufficiently large prescribed odd count, uniformly over
the target, a path of unit predecessors uses at most 419/210
shortcuts per odd input. Each individual gap belongs to 1 through 6.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Partners

variable {d x t : ℕ}

private theorem edge_path (u : ¬3 ∣ x) (b : Bool) :
    Path (gap b x) 1 (child b x) x := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (rule b x).1.ne'
  have eq := exact_gap u b
  rw [ht,pow_succ',mul_assoc] at eq
  have p : Path 1 1 (child b x) (2^t*x) := by
    simp [Path,orbit,shortcut,oddSteps,child_odd,eq]
  have h := p.join (halves t x)
  rwa [Nat.one_add,Nat.add_zero,← ht] at h

theorem word_path (u : ¬3 ∣ x) (w : Word d) :
    ¬3 ∣ endpt w x ∧ Path (price w x) d (endpt w x) x := by
  induction d with
  | zero => exact ⟨u,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨unit,p⟩ := ih (Fin.tail w)
    have step := (edge_path unit (w 0)).join p
    rw [Nat.add_comm (gap _ _),Nat.one_add] at step
    exact ⟨endpt_unit _ _,step⟩

/-- The same length threshold works simultaneously for all roots. -/
theorem cheap_words :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ x, ∃ w : Word d, 210 * price w x ≤ 419*d := by
  obtain ⟨C,bound⟩ := mean_price
  obtain ⟨t,ht⟩ := exists_nat_gt C
  refine ⟨t+1,by omega,fun d hd x => ?_⟩
  by_contra! high
  have le (w : Word d) : (419:ℝ)*d ≤ 210*price w x := by exact_mod_cast (high w).le
  have b := avg_mono le
  rw [avg_const,avg_mul] at b
  have lt : C < d := ht.trans_le (by exact_mod_cast (show t ≤ d by omega))
  linarith only [b,lt,bound d x,Nat.cast_nonneg (α := ℝ) d]

/-- Every ternary unit has a start that reaches it at the prescribed
odd count and within this time budget. -/
theorem inverse_speed :
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ x : ℕ, ¬3 ∣ x → ∃ e y,
      210*e ≤ 419*d ∧ ¬3 ∣ y ∧ y%2=1 ∧ Path e d y x := by
  obtain ⟨D,hD,good⟩ := cheap_words
  refine ⟨D,hD,fun d hd x u => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨w,b⟩ := good (i+1) hd x
  obtain ⟨unit,h⟩ := word_path u w
  exact ⟨_,_,b,unit,endpt_odd _ _,h⟩

end
end Routing
end ConjectureLab.Collatz
