module

public import ConjectureLab.CollatzSparseNumerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A nearly logarithmic bound on the total length

With a fixed number of links and fixed bound on the shifts,
the length is at most (1 + 1/m) log₂ x plus a constant for every
positive m. All uses of the subspace theorem are explicit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

theorem Chain.source (p : Chain H B k x y t u a) :
    H ≤ x ∨ (x = y ∧ t = 0) := by
  induction p with
  | nil => exact Or.inr ⟨rfl,rfl⟩
  | step _ _ src ih => exact Or.inl (ih.elim id fun e => e.1.symm ▸ src)

theorem Chain.first (p : Chain H B k x y t u a) (long : 0 < t) : H ≤ x :=
  p.source.resolve_right fun e => long.ne' e.2

theorem large_saving (px : 1 < x) (le : u ≤ t) (bad : x^(m+1) < (2^t)^m) :
    Saving (3*m+2) x u t := by
  have a : 1 < 3^u*x := px.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨Nat.zero_lt_of_lt px,a,?_⟩
  have first := Nat.pow_le_pow_left bad.le 3
  have second : 3^u ≤ (2^t)^2 := by
    rw [← pow_mul,Nat.mul_comm t, pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) le).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) t)
  exact (le_of_eq (by ring : x^(3*m+2)*(3^u*x)=(x^(m+1))^3*3^u)).trans
    ((Nat.mul_le_mul first second).trans_eq (by ring))

theorem Input.high (S : Input) (B k m : ℕ) :
    ∃ H : ℕ, ∀ i ≤ k, ∀ x y t u a, Chain H B i x y t u a → (2^t)^m ≤ x^(m+1) := by
  have all : ∀ᶠ D : ℕ in atTop, ∀ i : Fin (k+1), ∀ c ∈ coefficients B i.val,
      Excludes (3*m+2) D c :=
    Filter.eventually_all.mpr fun i => S.uniform (by omega) _
  obtain ⟨D,test⟩ := all.exists
  let H := D*((B+1)^2)^k + 2
  refine ⟨H,?_⟩
  intro i le x y t u a p
  by_contra! bad
  have pt : 0 < t := by
    by_contra! l
    rw [Nat.eq_zero_of_le_zero l,pow_zero,one_pow] at bad
    exact bad.not_ge (Nat.pow_pos p.pos)
  have large : 1 < x := lt_of_lt_of_le (by unfold H; omega) (p.first pt)
  have hi : D*((B+1)^2)^i ≤ H := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by positivity) le)).trans (Nat.le_add_right _ _)
  obtain ⟨c,mc,v,terms,dv⟩ := p.sparse hi
  exact test ⟨i,Nat.lt_succ_of_le le⟩ c mc x u t (large_saving large p.count bad) v terms dv

end
end Sparse
end ConjectureLab.Collatz
