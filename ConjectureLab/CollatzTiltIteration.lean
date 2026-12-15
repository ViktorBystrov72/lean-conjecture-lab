module

public import ConjectureLab.CollatzTiltSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing a finite set to a single row while appending binary digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def reach (J W k : ℕ) := W*(J^3)^k

theorem reach_succ (J W k : ℕ) :
    reach J W (k+1) = reach J (wider J W) k := by
  rw [reach,reach,wider,pow_succ]
  ring

theorem duration_mono (J U : ℕ) (h : W ≤ n) : duration J U W ≤ duration J U n := by
  unfold duration spread
  gcongr

theorem append_lt (a : z < 2^t) (b : r < 2^s) : 2^s*z+r < 2^(s+t) := by
  have e := Nat.mul_le_mul_left (2^s) (show z+1 ≤ 2^t from a)
  rw [mul_add,mul_one,← pow_add] at e
  exact (Nat.add_lt_add_left b _).trans_le e

theorem branch_empty (P : Row) : branch 0 0 P = P := by
  simp [branch,label,oddSteps,orbit]

variable {J U : ℕ} {S : Finset Row}

theorem iterate (j : 2^500 ≤ J) (o : J ≤ U) (w : U^10 ≤ W)
    (v : 300*reach J W k + duration J U (reach J W k) < 2^(J-2))
    (g : Fits W S) (s : S.Nonempty) (c : S.card ≤ W^3) (l : S.card ≤ U^k) :
    ∃ t ≤ k * duration J U (reach J W k), ∃ z < 2^t, (S.image (branch t z)).card ≤ 1 := by
  induction k generalizing W S with
  | zero =>
    refine ⟨0,Nat.zero_le _,0,by decide,?_⟩
    simpa only [pow_zero] using (card_image_le (f := branch 0 0)).trans l
  | succ k ih =>
    have jp : 0 < J := lt_of_lt_of_le (by positivity) j
    have up := jp.trans_le o
    have e : W ≤ reach J W (k+1) := Nat.le_mul_of_pos_right _ (by positivity)
    have h : Ready J U W := ⟨j,o,w,lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul_left _ e) (duration_mono _ _ e)) v⟩
    obtain ⟨r,a,b,d⟩ := h.reduce g s c
    let M := duration J U W
    let A := S.image (branch M r)
    have y : A.card ≤ U^k := by
      have u : U*(A.card-1) < U^k*U :=
        (lt_of_le_of_lt d (Nat.sub_lt (card_pos.mpr s) (by decide))).trans_le
          (by rwa [← pow_succ])
      rw [mul_comm _ U] at u
      have := Nat.lt_of_mul_lt_mul_left u
      omega
    have q : A.card ≤ wider J W ^ 3 :=
      card_image_le.trans (c.trans (Nat.pow_le_pow_left h.wmono _))
    rw [reach_succ] at v ⊢
    obtain ⟨t,f,z,m,n⟩ := ih (w.trans h.wmono) v b (s.image _) q y
    refine ⟨M+t,?_,2^M*z+r,append_lt m a,?_⟩
    · rw [Nat.succ_mul,add_comm]
      apply Nat.add_le_add f
      rw [← reach_succ]
      exact duration_mono _ _ e
    rw [show branch (M+t) (2^M*z+r) = branch t z ∘ branch M r from
      funext (branch_add M t z r),← image_image]
    exact n

end
end ConjectureLab.Collatz.Tilt
