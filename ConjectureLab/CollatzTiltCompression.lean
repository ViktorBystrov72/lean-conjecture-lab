module

public import ConjectureLab.CollatzTiltBandRisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A counting criterion for a simultaneous reduction
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def fee (m U : ℕ) (R : Row) (K : Row → Prop) (Q : Row) : ℝ :=
  U * mark (Q ≠ R) + m * mark (¬ K Q)

variable {S : Finset Row} {U : ℕ} {f : Row → Row} {R : Row} {K : Row → Prop}

theorem fee_nonneg (m U : ℕ) (R : Row) (K : Row → Prop) (Q : Row) :
    0 ≤ fee m U R K Q := add_nonneg
  (mul_nonneg (Nat.cast_nonneg _) (mark_nonneg _))
  (mul_nonneg (Nat.cast_nonneg _) (mark_nonneg _))

theorem kept (e : ∑ P ∈ S, fee S.card U R K (f P) < (S.card:ℝ)) :
    ∀ Q ∈ S.image f, K Q := by
  intro Q q
  obtain ⟨P,p,rfl⟩ := mem_image.mp q
  by_contra g
  have b : fee S.card U R K (f P) < (S.card:ℝ) :=
    (single_le_sum (f := fun P => fee S.card U R K (f P))
      (fun _ _ => fee_nonneg ..) p).trans_lt e
  rw [fee,yes g,mul_one] at b
  exact b.not_ge (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (mark_nonneg _)))

theorem fewer (e : ∑ P ∈ S, fee S.card U R K (f P) < (S.card:ℝ)) :
    U*((S.image f).card-1) < S.card := by
  let A := S.filter (fun P => f P ≠ R)
  have l : S.image f ⊆ insert R (A.image f) := by
    intro Q q
    obtain ⟨P,p,rfl⟩ := mem_image.mp q
    rcases eq_or_ne (f P) R with h|h
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨P,mem_filter.mpr ⟨p,h⟩,rfl⟩))
  have v : (S.image f).card ≤ A.card+1 :=
    (card_le_card l).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  have c : (U:ℝ)*A.card < S.card := by
    have h : (∑ P ∈ S, mark (f P ≠ R)) = (A.card:ℝ) := by
      unfold mark A
      rw [← sum_boole (R := ℝ) (fun P => f P ≠ R) S]
      apply sum_congr rfl
      intro P _
      split_ifs <;> rfl
    rw [← h,mul_sum]
    refine lt_of_le_of_lt (sum_le_sum ?_) e
    exact fun i _ => le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (mark_nonneg _))
  exact (Nat.mul_le_mul_left U (show (S.image f).card-1 ≤ A.card by omega)).trans_lt
    (by exact_mod_cast c)

end
end ConjectureLab.Collatz.Tilt
