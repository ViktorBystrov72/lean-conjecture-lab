module

public import ConjectureLab.CollatzMismatchMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic bound on every selected minimum
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem wide (h : Neighbor p u q v) : 1 < (p:ℝ)*gap q v := by
  linarith only [h.log_det,CurveBounds.log_three,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (good h.recd).le]

theorem Schedule.lower (h : Schedule n p u q v) : 3*(2*n+1) < p := by
  have e := cheap h.first.near
  apply Nat.lt_of_not_ge
  intro l
  have g := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr l) h.pair.good.le
  rw [Nat.cast_mul,Nat.cast_ofNat] at g
  exact (wide h.pair).not_ge (g.trans e)

theorem short_cost (h : Neighbor p u q v) (l : k < p)
    (f : Palindrome.Minimal k x) (a : 0 < x) (b : Palindrome.Bottom k x i m) :
    3*m < k*p := by
  have g : gap q v ≤ residue k :=
    h.shortest l (Palindrome.residue_bounds f.record.1).1
  have c := mul_lt_mul_of_pos_right (f.cost a b)
    (by exact_mod_cast h.pos.trans h.short : (0:ℝ) < p)
  have d := (wide h).trans_le (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
  have e := mul_le_mul_of_nonneg_left d.le (by positivity : (0:ℝ) ≤ 3*m)
  exact_mod_cast (by linarith only [c,e] : 3*(m:ℝ) < k*p)

theorem Frame.cost (f : Frame n p x w j k) (h : Schedule n p u q v) (l : x ≤ n)
    (b : Palindrome.Bottom k (orbit shortcut (w+j+1-k) (2^w*x)) i m) :
    3*m < k*p := by
  have z := f.positive
  have c := f.suffix.length
  have a := f.time
  rcases (c.trans a).eq_or_lt with e|e
  · have r := b.least w (by omega)
    rw [show w+j+1-k=0 by omega,show orbit shortcut 0 (2^w*x)=2^w*x by rfl,
      (Partners.halves w x).1] at r
    have := h.lower
    have := Nat.le_mul_of_pos_left p f.suffix.pos
    omega
  exact short_cost h.pair e (f.stop.picked f.suffix) (shortcut_positive (by positivity) _) b

end
end ConjectureLab.Collatz.Mismatch
