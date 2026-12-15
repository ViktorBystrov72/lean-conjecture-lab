module

public import ConjectureLab.CollatzSyncChildren
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighting the square root by the count gap
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def weight (j : ℕ) := (99/100:ℝ)^j
def energy (P : Node) := weight P.gap * amplitude P
def cost (P : Node) := weight P.gap * live P

theorem weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

theorem energy_nonneg (P : Node) : 0 ≤ energy P :=
  mul_nonneg (weight_pos _).le (sqrt_nonneg _)

theorem amp_move (P : Node) :
    move amplitude P ≤ (97/100)*amplitude P + live P := by
  have e : factor (tick (3^P.a*0+P.x)) + factor (tick (3^P.a*1+P.x)) = 194/100 := by
    rw [tick_zero]
    have := tick_one P.x P.a
    unfold factor
    split_ifs <;> first | omega | norm_num
  unfold move
  linarith only [amp_step P 0,amp_step P 1,congrArg (fun c => c*amplitude P) e]

theorem weight_step (P : Node) (i : ℕ) :
    99*energy (P.child i) ≤ 100*weight P.gap*amplitude (P.child i) := by
  have b : P.gap ≤ (P.child i).gap+1 := by
    rw [child_gap]
    unfold tick
    omega
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤99/100) (by norm_num) b
  rw [pow_succ] at h
  rw [energy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold weight; linarith only [h]) (sqrt_nonneg _)

theorem energy_move (P : Node) :
    99*move energy P ≤ 97*energy P + 100*cost P := by
  have l := mul_le_mul_of_nonneg_left (amp_move P) (weight_pos P.gap).le
  unfold move at l ⊢
  change _ ≤ 97*(weight P.gap*amplitude P)+100*(weight P.gap*live P)
  linarith only [l,weight_step P 0,weight_step P 1]

theorem energy_sum (t : ℕ) :
    2*spent t edge energy ≤ 99 + 100*spent t edge cost := by
  have e : energy edge = 1 := by norm_num [energy,edge,amplitude,offset,diff,weight]
  have b := (spent t edge).mono energy_move
  rw [Mass.scale,Mass.plus,Mass.scale,Mass.scale] at b
  linarith only [e,b,flow edge energy t,(walk t edge).nonneg energy_nonneg]

end
end ConjectureLab.Collatz.Synchronization
