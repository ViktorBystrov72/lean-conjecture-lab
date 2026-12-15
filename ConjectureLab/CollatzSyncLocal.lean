module

public import ConjectureLab.CollatzSyncDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding occupation at a positive gap by the number of moves there
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (delay)

def debt (j : ℕ) (P : Node) : ℝ := if P.gap=j then (delay j:ℝ)-credit P else 0

theorem debt_range (j : ℕ) (P : Node) : 0 ≤ debt j P ∧ debt j P ≤ delay j := by
  unfold debt
  split
  · rename_i e
    rw [← e]
    exact ⟨sub_nonneg.mpr (by exact_mod_cast credit_le P),sub_le_self _ (by positivity)⟩
  exact ⟨le_rfl,by positivity⟩

theorem debt_move (p : 0 < j) (P : Node) :
    here j P ≤ (2*(delay j:ℝ)+1)*active j P + 2*(move (debt j) P-debt j P) := by
  have b : 0 ≤ move (debt j) P := div_nonneg
    (add_nonneg (debt_range j _).1 (debt_range j _).1) (by norm_num)
  unfold here active
  by_cases h : P.gap=j
  · rw [yes h]
    by_cases g : P.mixed
    · rw [yes ⟨h,g⟩,mul_one]
      linarith only [b,(debt_range j P).2]
    rw [no (fun e => g e.2),mul_zero,move]
    have l := wait_drop g (h.symm ▸ p)
    have c : (credit (P.child 0):ℝ) + credit (P.child 1) + 1 ≤ 2*credit P := by
      exact_mod_cast l
    simp only [debt,(same_gap g).1,(same_gap g).2,h,ite_true]
    linarith only [c]
  rw [no h,no (fun e => h e.1),debt,ite_eq_right h]
  linarith only [b]

def zeroTime (t : ℕ) := spent t edge (active 0)

theorem zero_nonneg (t : ℕ) : 0 ≤ zeroTime t :=
  (spent t edge).nonneg fun _ => mark_nonneg _

theorem occupation (p : 0 < j) (t : ℕ) :
    spent t edge (here j) ≤ 4*((delay j:ℝ)+1)*(zeroTime t+1) := by
  have h := (spent t edge).mono (debt_move p)
  rw [Mass.plus,Mass.scale,Mass.scale,Mass.minus] at h
  have b := (walk t edge).mono (f := debt j) (g := fun _ => (delay j:ℝ))
    (fun Q => (debt_range j Q).2)
  rw [walk_const] at b
  have g := active_bound t j
  change _ ≤ 2*zeroTime t at g
  have l := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 2*(delay j:ℝ)+1)
  linarith only [h,flow edge (debt j) t,b,(debt_range j edge).1,l,
    zero_nonneg t,Nat.cast_nonneg (α := ℝ) (delay j)]

end
end ConjectureLab.Collatz.Synchronization
