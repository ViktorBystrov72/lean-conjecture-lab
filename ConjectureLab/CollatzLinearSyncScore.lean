module

public import ConjectureLab.CollatzLinearSyncDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A function with unit drift away from equal counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {P Q : Duo}

def score (G : ℕ) (P : Duo) : ℝ := dist G P.see.gap+4*funds P.see

theorem score_pos (G : ℕ) (P : Duo) : 0 ≤ score G P :=
  add_nonneg (sum_nonneg fun _ _ => slope_pos _ _) (mul_nonneg (by norm_num) (funds_nonneg _))

theorem score_zero (h : P.see.gap=0) (G : ℕ) : score G P = 0 := by
  rw [score,h,dist_zero,funds,ite_eq_left h]
  ring

theorem score_bound (h : Limits G J) (e : P.see.gap ≤ G) :
    score G P ≤ 100000000000000*((P.see.gap:ℝ)+J) := by
  have q := (funds_le P.see).trans (h.bound _ (by omega))
  rw [score]
  linarith only [q,dist_bound h e,Nat.cast_nonneg (α := ℝ) J,
    Nat.cast_nonneg (α := ℝ) P.see.gap]

theorem score_growth (h : Limits G J) (e : Q.see.gap ≤ G) (l : Q.see.gap ≤ P.see.gap+k) :
    score G Q ≤ score G P + (k+1:ℝ)*(10000000*J) := by
  have q := (funds_le Q.see).trans (h.bound _ (by omega))
  unfold score
  linarith only [q,funds_nonneg P.see,dist_growth h l,Nat.cast_nonneg (α := ℝ) J]

theorem gap_move (h : P.see.mixed) (e : P.row.1 < P.ref.1) (l : i ≤ 1) :
    (P.next i).see.gap = if parity P.ref i = 0 then P.see.gap-1 else P.see.gap+1 := by
  have := (mixed_iff P i l).mp h
  have := parity_le P.ref i
  have := parity_le P.row i
  rw [gap_value,gap_value,Duo.next,Duo.follow,branch_step,branch_step]
  simp only
  split <;> omega

theorem gap_expect (h : P.see.mixed) (e : P.row.1 < P.ref.1) (f : ℕ → ℝ) :
    advance bias (fun Q => f Q.see.gap) P =
      down*f (P.see.gap-1)+up*f (P.see.gap+1) := by
  simp only [advance,mix,vote,down,up,gap_move h e (by decide : 0 ≤ 1),gap_move h e le_rfl]
  have := parity_sum P.ref
  split_ifs <;> first | omega | ring

end
end ConjectureLab.Collatz.LinearSync
