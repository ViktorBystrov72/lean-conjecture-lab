module

public import ConjectureLab.CollatzLinearSyncStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loss of a tied row covers the displacement of every other row
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {S : Finset Row} {P R R' : Row} {ξ : ℝ}

theorem gap_growth (a : Top S R) (b : Top (act S t z) R') (p : P ∈ S) :
    (Duo.mk (branch t z P) R').see.gap ≤ (Duo.mk P R).see.gap+t ∧
    (Duo.mk (branch t z P) R').see.gap ≤ R.1+t := by
  have u := b.2 _ (act_mem p t z)
  have v := a.2.act t z _ b.1
  have l := (branch_bounds P t z).1
  rw [gap_value,gap_value]
  simp only
  omega

theorem paid_term (h : Limits G J) (a : Top S R) (g : R.1+duration J ≤ G)
    (b : Top (act S (duration J) z) R') (l : (act S (duration J) z).card < S.card)
    (n k : ℕ) (p : P ∈ S) :
    term G (bar J n (k+1) (act S (duration J) z)) R' (branch (duration J) z P) ≤
      term G (bar J n k S) R P := by
  obtain ⟨r,s⟩ := gap_growth a b p
  have w := score_growth h (s.trans g) r
  apply square_mono
  linarith only [w,bar_drop n J k l,allowance_bound h.pos]

theorem tie_step (h : Limits G J) (a : Top S R) (g : R.1+duration J ≤ G)
    (q : ¬Unique S R) (f : Valid S ξ) (u : total S ξ ≤ (n:ℝ)^2)
    (e : n < 2^J) (k : ℕ) :
    ∃ z < 2^duration J, ∃ R', Top (act S (duration J) z) R' ∧
      (act S (duration J) z).card < S.card ∧
      value G J n (k+1) R' (act S (duration J) z) (centre ξ (duration J) z) ≤
        value G J n k R S ξ + S.card*(bill J:ℝ) := by
  obtain ⟨z,m,w,o⟩ := resolve a q f u e h.pos
  have l := smaller a.1 w
  obtain ⟨R',b⟩ := top_exists (show (act S (duration J) z).Nonempty from ⟨_,act_mem a.1 _ _⟩)
  refine ⟨z,m,R',b,l,?_⟩
  have j := energy_image G (bar J n (k+1) (act S (duration J) z)) R R' S _ _
    ((erase_subset _ _).trans w)
  have y := j.trans (sum_le_sum fun _ p => paid_term h a g b l n k (mem_of_mem_erase p))
  have v : (102:ℝ) ≤ bill J := by linarith only [bill_bound h.pos,sq_nonneg (J:ℝ)]
  rw [value,value]
  unfold energy at *
  linarith only [y,o,total_pos S ξ,mul_le_mul_of_nonneg_left v
    (Nat.cast_nonneg (α := ℝ) S.card)]

end
end ConjectureLab.Collatz.LinearSync
