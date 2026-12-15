module

public import ConjectureLab.CollatzLinearSyncScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform decrease at every strict maximum
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ} {P : Duo}

theorem dist_move (p : 0 < k) (e : k ≤ G) :
    down*dist G (k-1)+up*dist G (k+1)+2+4*(lag (k-1)+lag (k+1)) = dist G k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have q := slope_eq (show j < G by omega)
  rw [toll] at q
  rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,dist_succ G (j+1),dist_succ G j]
  linarith only [q,congrArg (· * dist G j) prob.1,congrArg (· * slope G j) prob.1]

theorem move_decrease (h : P.see.mixed) (e : P.row.1 < P.ref.1) (l : P.see.gap ≤ G) :
    advance bias (score G) P+1 ≤ score G P := by
  let f (j : ℕ) := dist G j+4*lag j
  have a (Q : Duo) : score G Q ≤ f Q.see.gap :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (funds_le _) (by norm_num))
  have g := mix_mono bias P.ref (a (P.next 0)) (a (P.next 1))
  change advance bias (score G) P ≤ advance bias (fun Q => f Q.see.gap) P at g
  rw [gap_expect h e] at g
  have v := dist_move (by rw [gap_value]; omega : 0 < P.see.gap) l
  have b := mul_nonneg prob.2.1.le (lag_pos (P.see.gap+1))
  have c := mul_nonneg prob.2.2.1.le (lag_pos (P.see.gap-1))
  have d := congrArg (· * lag (P.see.gap+1)) prob.1
  have u := congrArg (· * lag (P.see.gap-1)) prob.1
  unfold f at g
  rw [score]
  linarith only [g,v,b,c,d,u,funds_nonneg P.see]

theorem decrease (e : P.row.1 < P.ref.1) (l : P.see.gap ≤ G) :
    advance bias (score G) P+1 ≤ score G P := by
  by_cases h : P.see.mixed
  · exact move_decrease h e l
  have g := funds_drop bias P h (by rw [gap_value]; omega)
  rw [advance,score,score,score,next_gap,next_gap,(same_gap h).1,(same_gap h).2,
    mix_plus,mix_same,mix_scale]
  linarith only [g]

end
end ConjectureLab.Collatz.LinearSync
