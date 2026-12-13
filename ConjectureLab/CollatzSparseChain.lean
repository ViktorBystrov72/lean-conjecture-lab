module

public import ConjectureLab.CollatzSparseLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bounded number of translations

The floor applies to the source of each link. The final target can
be arbitrarily small. For any prescribed floor we can remove a
bounded suffix to put all remaining sources above that floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

inductive Chain (H B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → Prop
  | nil {x : ℕ} (px : 0 < x) : Chain H B 0 x x 0 0 0
  | step {x y t u : ℕ} {a : ℤ} {k z r w : ℕ} {b : ℤ}
      (prev : Chain H B k x y t u a) (e : Link B y z r w b) (hi : H ≤ y) :
      Chain H B (k+1) x z (t+r) (u+w) b

theorem Chain.pos (c : Chain H B k x y t u a) : 0 < x := by
  induction c with
  | nil px => exact px
  | step _ _ _ ih => exact ih

theorem Chain.size (c : Chain H B k x y t u a) : a.natAbs ≤ B := by
  cases c with
  | nil => simp
  | step _ e _ => exact e.size

theorem Chain.count (c : Chain H B k x y t u a) : u ≤ t := by
  induction c with
  | nil => exact le_rfl
  | step _ e _ ih => exact Nat.add_le_add ih e.count

theorem Chain.growth (c : Chain H B k x y t u a) :
    2^t*y ≤ ((B+1)^2)^k * (3^u*x) := by
  induction c with
  | nil => simp
  | @step x y t u a k z r w b prev e _ ih =>
    calc
      _ = 2^t * (2^r*z) := by rw [pow_add,mul_assoc]
      _ ≤ 2^t * ((B+1)^2*(3^w*y)) := Nat.mul_le_mul_left _ e.growth
      _ = ((B+1)^2*3^w) * (2^t*y) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ,pow_add]; ring)

theorem trim (H B k : ℕ) :
    ∃ W : ℕ, ∀ x y t u a, Chain 0 B k x y t u a →
      Chain H B k x y t u a ∨
      (y ≤ W ∧ ∃ i ≤ k, ∃ m s w b, Chain H B i x m s w b ∧ t ≤ s+W) := by
  induction k with
  | zero =>
    refine ⟨0,fun x y t u a c => Or.inl ?_⟩
    cases c with | nil px => exact .nil px
  | succ k ih =>
    obtain ⟨W,f⟩ := ih
    let L := H+W
    let Z := (B+1)^2 * (3^(L+B)*L)
    refine ⟨Z+L+B+W,?_⟩
    intro x y t u a c
    cases c with
    | @step x y t u a k z r w b prev e _ =>
      rcases f _ _ _ _ _ prev with ok|⟨le,i,lt,m,s,l,c,init,h⟩
      · by_cases hi : H ≤ y
        · exact Or.inl (.step ok e hi)
        have ⟨tr,sz⟩ := e.bounded (H:=L) (by unfold L; omega)
        exact Or.inr ⟨sz.trans (show Z ≤ Z+L+B+W by omega),
          k,by omega,y,t,u,a,ok,by omega⟩
      · have ⟨tr,sz⟩ := e.bounded (H:=L) (by unfold L; omega)
        exact Or.inr ⟨sz.trans (show Z ≤ Z+L+B+W by omega),
          i,by omega,m,s,l,c,init,by omega⟩

end
end Sparse
end ConjectureLab.Collatz
