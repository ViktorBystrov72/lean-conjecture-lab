module

public import ConjectureLab.CollatzLinearSyncSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling the increase of the shifted square for one pair
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {P : Duo}

def change (G : ℕ) (P : Duo) (i : ℕ) : ℝ :=
  score G (P.next i)+1-score G P

theorem change_sq (h : Limits G J) (p : P.see.gap < G) (i : ℕ) :
    change G P i ^ 2 ≤ 1000000000000000*(J:ℝ)^2 := by
  have u := gap_next P i
  have v : P.see.gap ≤ (P.next i).see.gap+1 := by
    have := parity_le P.row i
    have := parity_le P.ref i
    rw [gap_value,gap_value,Duo.next,Duo.follow,branch_step,branch_step]
    simp only
    omega
  have a := score_growth h (by omega) u
  have b := score_growth h p.le v
  rw [Nat.cast_one] at a b
  have l : (1:ℝ) ≤ J := by exact_mod_cast h.pos
  have c : |change G P i| ≤ 30000000*J := by
    unfold change
    exact abs_le.mpr ⟨by linarith only [b,l],by linarith only [a,l]⟩
  have q := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at q
  linarith only [q,sq_nonneg (J:ℝ)]

theorem shifted (h : Limits G J) (e : P.row.1 < P.ref.1)
    (p : P.see.gap < G) (w : ℝ) :
    advance bias (fun Q => square (score G Q+(w+1))) P ≤
      square (score G P+w)+1000000000000000*(J:ℝ)^2 := by
  have a : mix bias P.ref (change G P 0) (change G P 1) ≤ 0 := by
    have g := decrease e p.le
    unfold advance at g
    unfold change
    rw [show ∀ x : ℝ, x+1-score G P = x+(1-score G P) from fun x => by ring,
      show score G (P.next 1)+1-score G P = score G (P.next 1)+(1-score G P) by ring,
      mix_plus,mix_same]
    linarith only [g]
  have b := mix_square _ (score G P+w) _ _ _ a (change_sq h p 0) (change_sq h p 1)
  have t (i) : score G P+w+change G P i = score G (P.next i)+(w+1) := by
    unfold change
    ring
  rwa [t 0,t 1] at b

end
end ConjectureLab.Collatz.LinearSync
