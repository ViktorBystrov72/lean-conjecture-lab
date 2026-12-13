module

public import ConjectureLab.CollatzSparseChain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Telescoping a chain at the changes of shift

Keep the last shift on the output. A new link adds only one
coordinate, the product of a power of two and a power of three.
Its coefficient is the difference of the new and old shifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

def coeff (c : Fin k → ℤ) : Fin k → ℚ := fun i => c i

def appendShift (c : Fin k → ℤ) (a b : ℤ) : Fin (k+1) → ℤ :=
  Fin.cons (b-a) c

def appendTerm (t w : ℕ) (v : Fin k → ℕ) : Fin (k+1) → ℕ :=
  Fin.cons (2^t * 3^w) (fun i => v i * 3^w)

theorem form_append (c : Fin k → ℤ) (v : Fin k → ℕ) (a b : ℤ) (t w : ℕ) :
    form (coeff (appendShift c a b)) (appendTerm t w v) =
      (b-a:ℚ) * (2^t*3^w) + form (coeff c) v * 3^w := by
  rw [form,Fin.sum_univ_succ]
  simp only [coeff,appendShift,appendTerm,Fin.cons_zero,Fin.cons_succ,form,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,Finset.sum_mul,mul_assoc]

theorem Link.append (e : Link B y z r w b) {c : Fin k → ℤ} {v : Fin k → ℕ}
    (l : ((3^u*x:ℕ):ℚ) + form (coeff c) v = 2^t * ((y:ℚ)+a)) :
    ((3^(u+w)*x:ℕ):ℚ) + form (coeff (appendShift c a b)) (appendTerm t w v) =
      2^(t+r) * ((z:ℚ)+b) := by
  have f : (2:ℚ)^r * (z+b) = 3^w * (y+b) := by exact_mod_cast e.eq
  rw [form_append]
  push_cast at l ⊢
  rw [pow_add,pow_add]
  linear_combination (3:ℚ)^w * l - (2:ℚ)^t * f

theorem Chain.pos_of_target (p : Chain H B k x y t u a) : 0 < y := by
  cases p with
  | nil px => exact px
  | step _ e _ => exact e.next

theorem Chain.term_bound (p : Chain H B k x y t u a) (src : H ≤ y)
    (hi : D*((B+1)^2)^k ≤ H) : D*2^t ≤ 3^u*x := by
  apply Nat.le_of_mul_le_mul_right _ (p.pos_of_target)
  calc
    _ = D*(2^t*y) := by ring
    _ ≤ D*(((B+1)^2)^k * (3^u*x)) := Nat.mul_le_mul_left _ p.growth
    _ ≤ _ := (le_of_eq (by ring : D*(((B+1)^2)^k * (3^u*x)) =
      (3^u*x)*(D*((B+1)^2)^k))).trans (Nat.mul_le_mul_left _ (hi.trans src))

theorem Terms.append {X : ℕ} {v : Fin k → ℕ} (e : Terms D X v) (l : D*2^t ≤ X) (w : ℕ) :
    Terms D (X*3^w) (appendTerm t w v) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [appendTerm,Fin.cons_zero,← mul_assoc]
    exact ⟨⟨_,_,rfl⟩,Nat.mul_le_mul_right _ l⟩
  | succ i =>
    rw [appendTerm,Fin.cons_succ,← mul_assoc]
    exact ⟨by simpa using (e i).1.scale 0 w,Nat.mul_le_mul_right _ (e i).2⟩

end
end Sparse
end ConjectureLab.Collatz
