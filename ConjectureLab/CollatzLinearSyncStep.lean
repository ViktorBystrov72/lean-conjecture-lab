module

public import ConjectureLab.CollatzLinearSyncCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting digit use and the value of one transition
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S : Finset Row} {R : Row} {ξ : ℝ}

theorem transition (h : Limits G J) (a : Top S R) (g : R.1+duration J ≤ G)
    (f : Valid S ξ) (u : value G J n k R S ξ < (n:ℝ)^2)
    (e : n < 2^J) :
    ∃ t z, z < 2^t ∧ t+duration J*(act S t z).card ≤ 1+duration J*S.card ∧
      ∃ R', Top (act S t z) R' ∧
      value G J n (k+1) R' (act S t z) (centre ξ t z) ≤
        value G J n k R S ξ + S.card*(bill J:ℝ) := by
  by_cases q : Unique S R
  · have b : R.1 < G := by unfold duration at g; have := h.pos; omega
    obtain ⟨i,l,p⟩ := strict_step h b q f n k
    exact ⟨1,i,by omega,Nat.add_le_add_left (Nat.mul_le_mul_left _ (act_size _ _ _)) _,
      _,a.next q i,p⟩
  obtain ⟨z,l,P,b,r,w⟩ :=
    tie_step h a g q f ((total_le_value _ _ _ _ _ _ _).trans u.le) e k
  refine ⟨_,z,l,?_,P,b,w⟩
  have m := Nat.mul_le_mul_left (duration J) r
  rw [Nat.succ_eq_add_one,mul_add,mul_one] at m
  omega

theorem act_zero (S : Finset Row) : act S 0 0 = S := by
  simp only [act,funext branch_empty,image_id']

theorem value_add (p : S.card ≤ M) {v w y : ℝ}
    (h : w ≤ v + k*(M:ℝ)*bill J) (l : y ≤ w+S.card*(bill J:ℝ)) :
    y ≤ v+(↑(k+1:ℕ):ℝ)*M*bill J := by
  rw [Nat.cast_succ]
  linarith only [h,l,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr p : (S.card:ℝ) ≤ M) (Nat.cast_nonneg (α := ℝ) (bill J))]

end
end ConjectureLab.Collatz.LinearSync
