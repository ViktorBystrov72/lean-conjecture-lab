module

public import ConjectureLab.CollatzLinearSyncSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A linear bound for the compensated distance
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {G : ℕ}

def dist (G g : ℕ) := ∑ j ∈ range g, slope G j

theorem dist_succ (G g : ℕ) : dist G (g+1) = dist G g+slope G g :=
  sum_range_succ _ _

theorem dist_zero (G : ℕ) : dist G 0 = 0 := by simp [dist]

theorem dist_mono (G : ℕ) : Monotone (dist G) := by
  apply monotone_nat_of_le_succ
  intro g
  rw [dist_succ]
  exact le_add_of_nonneg_right (slope_pos _ _)

theorem dist_growth (h : Limits G J) (l : j ≤ i+k) :
    dist G j ≤ dist G i + k*(10000000*J:ℝ) := by
  apply (dist_mono G l).trans
  clear l
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc,dist_succ,Nat.cast_succ]
    linarith only [ih,slope_bound h (i+k)]

theorem lag_sum_step (k : ℕ) :
    (Fusion.cost (k+1):ℝ) = Fusion.cost k + lag (k+1)+1 := by
  rw [Fusion.cost,lag]
  push_cast
  ring

theorem dist_telescope (e : k ≤ G) :
    (down-up)*dist G k-up*slope G k+4*lag k ≤
      4*(lag 0 + Fusion.cost k + Fusion.cost (k+1)) := by
  induction k with
  | zero =>
    rw [dist_zero,mul_zero]
    linarith only [mul_nonneg prob.2.2.1.le (slope_pos G 0),
      Nat.cast_nonneg (α := ℝ) (Fusion.cost 0),Nat.cast_nonneg (α := ℝ) (Fusion.cost (0+1))]
  | succ k ih =>
    have u := slope_eq (show k < G by omega)
    unfold toll at u
    rw [dist_succ]
    linarith only [ih (by omega),u,lag_sum_step (k+1),lag_sum_step k]

theorem dist_bound (h : Limits G J) (e : k ≤ G) :
    dist G k ≤ 10000000000000*((k:ℝ)+J) := by
  have f (i : ℕ) : 2*(Fusion.cost i:ℝ) ≤ 7*i := by exact_mod_cast Fusion.cost_le i
  have b := f (k+1)
  rw [Nat.cast_succ] at b
  have g := dist_telescope e
  rw [prob.2.2.2,up,bias] at g
  dsimp only at g
  linarith only [b,f k,g,lag_pos k,slope_bound h k,h.bound 0 (by omega),
    show (1:ℝ) ≤ J by exact_mod_cast h.pos,Nat.cast_nonneg (α := ℝ) k]

end
end ConjectureLab.Collatz.LinearSync
