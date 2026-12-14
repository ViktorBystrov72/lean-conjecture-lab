module

public import ConjectureLab.CollatzGapElimination
public import ConjectureLab.CollatzCoalescenceDeadline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Offsets with few odd inputs are short sums of powers of two and three
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Positions

variable {A n s d t k u w x i j : ℕ}

def Term (s d x : ℕ) := ∃ i ≤ s, ∃ j ≤ d, x=2^i*3^j

theorem Term.smooth (e : Term s d x) : Smooth x := by
  obtain ⟨i,_,j,_,a⟩ := e
  exact ⟨i,j,a⟩

theorem expansion (b : Pattern t k w) (l : t ≤ s) (e : k+u ≤ d) :
    ∃ v : Fin k → ℕ, (∀ i, Term s d (v i)) ∧ ∑ i, v i = 3^u*w := by
  induction b generalizing u with
  | nil => exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp⟩
  | @snoc i r k z a f ih =>
    obtain ⟨v,h,g⟩ := ih (f.le.trans l) (by omega : k+(u+1) ≤ d)
    refine ⟨Fin.cons (2^i*3^u) v,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨i,f.le.trans l,u,by omega,by simp⟩
      | succ j => simpa using h j
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,g,pow_succ]
    ring

theorem three_bound (v : d ≤ A*n) : 3^d ≤ 2^(2*A*n) := by
  rw [mul_assoc,pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) v).trans
    (Nat.pow_le_pow_left (by decide) _)

theorem size_bound (hi : s ≤ 4*A*n) (v : d ≤ A*n) :
    2^s*3^d ≤ (2^n)^(6*A) := by
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (three_bound v)).trans_eq ?_
  rw [← pow_add,← pow_mul]
  congr 1
  ring

theorem Term.small (e : Term s d x) (hi : s ≤ 4*A*n) (v : d ≤ A*n) :
    Small (6*A) n (s+2*n) x := by
  obtain ⟨i,b,j,l,rfl⟩ := e
  refine ⟨(Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) b)
    (Nat.pow_le_pow_right (by decide) l)).trans (size_bound hi v),
    j,2^i,mul_comm _ _,Nat.two_pow_pos _,?_⟩
  rw [pow_add,show (2^n:ℕ)^2=(2:ℕ)^(2*n) by rw [← pow_mul,mul_comm]]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) b)

theorem first_small (p : 0 < x) (u : x ≤ 3^d) (lo : 2*A*n ≤ s) (hi : s ≤ 4*A*n)
    (v : d ≤ A*n) : Small (6*A) n (s+2*n) x := by
  refine ⟨u.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (size_bound hi v)),
    0,x,by simp,p,?_⟩
  rw [pow_add,show (2^n:ℕ)^2=(2:ℕ)^(2*n) by rw [← pow_mul,mul_comm]]
  exact Nat.mul_le_mul_right _
    (u.trans ((three_bound v).trans (Nat.pow_le_pow_right (by decide) lo)))

end
end ConjectureLab.Collatz.SparseGap
