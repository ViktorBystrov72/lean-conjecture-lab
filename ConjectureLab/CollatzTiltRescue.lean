module

public import ConjectureLab.CollatzTiltAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform cost for returns with equal counts and bounded separation
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias) (P : Duo)

theorem survival_loss (t : ℕ) :
    live P.see - walk t P.see live ≤ 2^t * (P.alive - mean θ t P Duo.alive) := by
  rw [walk_live]
  let f := fun z => P.alive - (P.follow t z).alive
  have p (z : ℕ) : 0 ≤ f z := by
    apply sub_nonneg.mpr
    rw [alive_eq,alive_eq]
    exact mark_mono fun h e => h (congrArg (branch t z) e)
  have h := digits_lower θ P.ref t p
  unfold f at h
  rw [Mass.minus,Mass.minus,avg_const,digits_const] at h
  have e : (fun z => (P.follow t z).alive) = risk t P.see.left P.see.right :=
    funext (alive_risk P t)
  conv at h => lhs; rw [e]
  exact h

theorem tilted_saving (b : m < 2^k) :
    near m P.see ≤ 4^(3*k)*(P.alive - mean θ (3*k) P Duo.alive) := by
  have h := (saving b P.see).trans
    (mul_le_mul_of_nonneg_left (survival_loss θ P (3*k)) (by positivity))
  rwa [← mul_assoc,← mul_pow,show (2:ℝ)*2=4 by norm_num] at h

theorem window_loss (t n : ℕ) :
    visitSum θ t P Duo.alive -
      visitSum θ t P (fun Q => mean θ n Q Duo.alive) ≤ n := by
  induction n with
  | zero => simp [mean_zero]
  | succ n ih =>
    have h := telescope θ P (fun Q => mean θ n Q Duo.alive) t
    have e : advance θ (fun Q => mean θ n Q Duo.alive) =
        fun Q => mean θ (n+1) Q Duo.alive := funext fun Q => (mean_succ θ Q _ n).symm
    rw [e,mean_add] at h
    push_cast
    linarith only [ih,h,survival_le θ P n,alive_le P,(mean θ (t+n) P).nonneg alive_nonneg]

theorem close_time (b : m < 2^k) (t : ℕ) :
    visitSum θ t P (fun Q => near m Q.see) ≤ 4^(3*k)*(3*k:ℝ) := by
  have h := (visitSum θ t P).mono (fun Q => tilted_saving θ Q b)
  rw [Mass.scale,Mass.minus] at h
  have e := window_loss θ P t (3*k)
  push_cast at e
  exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

end
end ConjectureLab.Collatz.Tilt
