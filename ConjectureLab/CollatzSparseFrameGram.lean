module

public import ConjectureLab.CollatzSparseFrameTransport
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A primitive integral description and its Gram determinant

The equation rows of the distinguished space have disjoint support.
A transversal gives an identity minor, and the Gram determinant is
the product of the block sizes. This integer is at most 2^dim T.
We also give the bound on its cube by 3^n.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Module

noncomputable section

variable {n : ℕ} {B : Finset (Finset (Fin n))}
  {w : Triple n} {o : Fin n} {S : Systems n} {T : Submodule ℚ (Fin n → ℚ)}

def incidence (B : Finset (Finset (Fin n))) : Matrix B (Fin n) ℤ :=
  Matrix.of fun I i => if i ∈ I.val then 1 else 0

structure DisjointBlocks (B : Finset (Finset (Fin n))) : Prop where
  full : ∀ I ∈ B, I.Nonempty
  apart : ∀ I ∈ B, ∀ J ∈ B, I ≠ J → Disjoint I J

namespace DisjointBlocks

theorem section_minor (h : DisjointBlocks B) :
    ∃ s : B → Fin n, Function.Injective s ∧
      (incidence B).submatrix id s = 1 ∧ ((incidence B).submatrix id s).det=1 := by
  choose s a using fun I : B => h.full I.val I.property
  have unique (I J : B) (hij : s J ∈ I.val) : I=J := by
    apply Subtype.ext
    by_contra bad
    exact disjoint_left.mp (h.apart _ I.property _ J.property bad) hij (a J)
  have eq : (incidence B).submatrix id s=1 := by
    ext I J
    rw [Matrix.submatrix_apply,incidence,Matrix.of_apply,id_eq,Matrix.one_apply]
    by_cases e : I=J
    · subst I
      simp [a]
    exact (ite_eq_right (fun q => e (unique I J q))).trans (ite_eq_right e).symm
  exact ⟨s,fun I J he => unique I J (he ▸ a I),eq,by rw [eq,Matrix.det_one]⟩

theorem gram (h : DisjointBlocks B) :
    incidence B * (incidence B).transpose =
      Matrix.diagonal (fun I : B => (I.val.card:ℤ)) := by
  ext I J
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases e : I=J
  · subst J
    simp [incidence]
  rw [ite_eq_right e]
  apply sum_eq_zero
  intro i _
  rw [Matrix.transpose_apply,incidence,Matrix.of_apply,Matrix.of_apply]
  by_cases hi : i∈I.val
  · have nj : i∉J.val :=
      disjoint_left.mp (h.apart _ I.property _ J.property (fun a => e (Subtype.ext a))) hi
    rw [ite_eq_right nj,mul_zero]
  rw [ite_eq_right hi,zero_mul]

theorem determinant (h : DisjointBlocks B) :
    (incidence B * (incidence B).transpose).det = ((∏ I ∈ B, I.card : ℕ):ℤ) := by
  rw [h.gram,Matrix.det_diagonal,Nat.cast_prod,← prod_attach B,attach_eq_univ]

theorem total (h : DisjointBlocks B) : ∑ I ∈ B, I.card ≤ n := by
  rw [← card_biUnion (t:=fun I => I) (s:=B) (fun I hi J hj e => h.apart I hi J hj e)]
  simpa only [Fintype.card_fin] using card_le_univ (B.biUnion fun I => I)

theorem two_bound (h : DisjointBlocks B) : ∏ I ∈ B, I.card ≤ 2^(n-B.card) := by
  have le : ∏ I ∈ B, I.card ≤ ∏ I ∈ B, 2^(I.card-1) := by
    apply prod_le_prod
    intro I hi
    have pos := card_pos.mpr (h.full I hi)
    have hpow := Nat.lt_two_pow_self (n:=I.card-1)
    omega
  rw [prod_pow_eq_pow_sum] at le
  have e : (∑ I ∈ B, (I.card-1)) + B.card = ∑ I ∈ B, I.card := by
    calc
      _ = (∑ I ∈ B, (I.card-1)) + ∑ _ ∈ B, 1 := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun I hi => Nat.sub_add_cancel (card_pos.mpr (h.full I hi))
  exact le.trans (Nat.pow_le_pow_right (by decide) (by have := h.total; omega))

theorem cube_le (a : ℕ) : a^3 ≤ 3^a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rcases lt_or_ge a 3 with lt|le
    · obtain rfl|rfl|rfl : a=0 ∨ a=1 ∨ a=2 := by omega
      all_goals norm_num
    have b : 3*(a+1) ≤ 4*a := by omega
    have c := Nat.pow_le_pow_left b 3
    rw [mul_pow,mul_pow] at c
    rw [pow_succ 3]
    omega

theorem three_bound (h : DisjointBlocks B) : (∏ I ∈ B, I.card)^3 ≤ 3^n := by
  rw [← prod_pow]
  apply le_trans _ (Nat.pow_le_pow_right (by decide) h.total : 3^(∑ I ∈ B, I.card) ≤ 3^n)
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun I _ => cube_le I.card

end DisjointBlocks

theorem Maximizer.primitive (a : Maximizer S w T) (norm : HeightGrid.Normalized o w) :
    ∃ B : Finset (Finset (Fin n)), B.card=n-finrank ℚ T ∧ DisjointBlocks B ∧
      (∀ x, x∈T ↔ ∀ I ∈ B, (∑ i ∈ I, x i)=0) ∧
      (∃ s : B → Fin n, Function.Injective s ∧ ((incidence B).submatrix id s).det=1) ∧
      (incidence B * (incidence B).transpose).det = ((∏ I ∈ B, I.card : ℕ):ℤ) ∧
      (∏ I ∈ B, I.card) ≤ 2^finrank ℚ T ∧ (∏ I ∈ B, I.card)^3 ≤ 3^n := by
  obtain ⟨B,c,r,s,e⟩ := a.disjoint norm
  have h : DisjointBlocks B := ⟨r,s⟩
  obtain ⟨f,inj,_,det⟩ := h.section_minor
  refine ⟨B,c,h,e,⟨f,inj,det⟩,h.determinant,?_,h.three_bound⟩
  have v := h.two_bound
  rwa [c,Nat.sub_sub_self a.proper.le] at v

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
