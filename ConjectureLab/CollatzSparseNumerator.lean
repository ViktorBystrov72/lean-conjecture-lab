module

public import ConjectureLab.CollatzSparseExpansion
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite set of possible coefficient vectors

All exponents can vary. Once the shifts and number of pieces are
bounded the coefficient vectors range over a fixed finite set.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

theorem Chain.expansion (p : Chain H B k x y t u a) (hi : D*((B+1)^2)^k ≤ H) :
    ∃ (c : Fin k → ℤ) (v : Fin k → ℕ), (∀ i, (c i).natAbs ≤ 2*B) ∧
      Terms D (3^u*x) v ∧
      ((3^u*x:ℕ):ℚ) + form (coeff c) v = 2^t * ((y:ℚ)+a) := by
  induction p with
  | nil px =>
    refine ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    simp [form]
  | @step x y t u a k z r w b prev e src ih =>
    have low : D*((B+1)^2)^k ≤ H := le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.le_succ k))) hi
    obtain ⟨c,v,size,terms,l⟩ := ih low
    refine ⟨appendShift c a b,appendTerm t w v,?_,?_,e.append l⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [appendShift,Fin.cons_zero]
        exact (Int.natAbs_sub_le b a).trans (by have := e.size; have := prev.size; omega)
      | succ i => simpa only [appendShift,Fin.cons_succ] using size i
    · rw [show 3^(u+w)*x = (3^u*x)*3^w by rw [pow_add]; ring]
      exact terms.append (prev.term_bound src low) w

def coefficients (B k : ℕ) : Finset (Fin k → ℚ) :=
  (Fintype.piFinset (fun _ : Fin k => Icc (-(2*(B:ℤ))) (2*B))).image coeff

theorem in_coefficients {c : Fin k → ℤ} (size : ∀ i, (c i).natAbs ≤ 2*B) :
    coeff c ∈ coefficients B k := by
  apply Finset.mem_image_of_mem
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [Finset.mem_Icc]
  have := size i
  omega

theorem Chain.sparse (p : Chain H B k x y t u a) (hi : D*((B+1)^2)^k ≤ H) :
    ∃ c ∈ coefficients B k, ∃ v : Fin k → ℕ,
      Terms D (3^u*x) v ∧ Divides c (3^u*x) t v := by
  obtain ⟨c,v,size,terms,e⟩ := p.expansion hi
  exact ⟨coeff c,in_coefficients size,v,terms,(y:ℤ)+a,by push_cast; push_cast at e; exact e⟩

end
end Sparse
end ConjectureLab.Collatz
