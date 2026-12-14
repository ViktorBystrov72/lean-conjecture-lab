module

public import ConjectureLab.CollatzUnscaled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.Finite.Lattice

/-!
# A threshold for the original start

Compare two starts at the same odd count, without any scaling. A
single witness suffices in one direction. The converse gives a
growing family of witnesses at each sufficiently large count 4s.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Partners

variable {n s y : ℕ}

def Wide (s n y : ℕ) : Prop :=
  orbit grow (4*s) n = orbit grow (4*s) y ∧ 2^s*n ≤ y

theorem Wide.reaches (h : Wide s n y) (pos : 0 < n) (hs : 0 < s) :
    ReachesOne step n := by
  have c : Cross s 0 n y := by simpa [Cross,Wide] using h
  exact c.reaches pos hs

/-- On a successful orbit each additional block of 315 units of s
eventually doubles the guaranteed number of distinct witnesses. -/
theorem unscaled_crossings (pos : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, 0 < A ∧ ∀ s ≥ A, ∃ S : Finset ℕ, S.card = 2^((s-A)/315) ∧
      ∀ y ∈ S, Wide s n y := by
  obtain ⟨a,i,h⟩ := (reaches_iff_grow pos).mp reach
  obtain ⟨B,near⟩ := unscaled_near pos reach
  let A := B+210+a+5
  refine ⟨A,by unfold A; omega,fun s hs => ?_⟩
  obtain ⟨S,card,good⟩ := near (4*s) ((s-A)/315) 1 (by unfold A at *; omega)
  have big := (Nat.mul_le_mul_right n (margin (s := s) (by unfold A at hs; omega))).trans
    (fast h (by unfold A at hs; omega))
  have le : 2*(3^(4*s)*(2^s*n)) ≤ orbit grow (4*s) n := by
    rw [pow_mul,← mul_assoc ((3^4)^s),← mul_pow,← mul_assoc]
    exact big
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨same,high⟩ := good y hy
  refine ⟨same,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^(4*s))⟩
  rw [pow_one] at high
  omega

theorem reaches_iff_wide (pos : 0 < n) :
    ReachesOne step n ↔ ∃ s y, 0 < s ∧ Wide s n y := by
  constructor
  · intro reach
    obtain ⟨A,p,h⟩ := unscaled_crossings pos reach
    obtain ⟨S,card,good⟩ := h A le_rfl
    obtain ⟨y,hy⟩ := card_pos.mp (card.symm ▸ Nat.two_pow_pos _)
    exact ⟨A,y,p,good y hy⟩
  · rintro ⟨s,y,hs,h⟩
    exact h.reaches pos hs

theorem collatz_iff_wide :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ s y, 0 < s ∧ Wide s n y := by
  exact forall_congr' fun _ => forall_congr' fun pos => reaches_iff_wide pos

/-- Contrast with `Partners.finite_of_escape`. This implication
does not classify the partners of a hypothetical different cycle. -/
theorem infinite_of_reach (pos : 0 < n) (reach : ReachesOne step n) :
    {y | Together n y}.Infinite := by
  obtain ⟨A,_,h⟩ := unscaled_crossings pos reach
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M,upper⟩
  obtain ⟨S,card,good⟩ := h (M+A) (by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (card.symm ▸ Nat.two_pow_pos _)
  obtain ⟨eq,high⟩ := good y hy
  have lt : M < y :=
    (show M ≤ M+A by omega).trans_lt
      (Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_right _ pos).trans high))
  exact lt.not_ge (upper (show Together n y from
    (together_iff_grow pos (by omega)).mpr ⟨_,eq⟩))

end
end Routing
end ConjectureLab.Collatz
