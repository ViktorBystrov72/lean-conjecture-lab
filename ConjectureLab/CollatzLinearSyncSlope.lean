module

public import ConjectureLab.CollatzLinearSyncPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compensating for the cost of waiting at adjacent gaps
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

def bias : Bias := ⟨1/1000000,by norm_num,le_rfl⟩
def down : ℝ := (1+bias.η)/2
def up : ℝ := (1-bias.η)/2

def lag (j : ℕ) : ℝ := Fusion.delay j

structure Limits (G J : ℕ) : Prop where
  pos : 1 ≤ J
  bound : ∀ j ≤ G+1, lag j ≤ J

variable {G : ℕ}

theorem lag_pos (j : ℕ) : 0 ≤ lag j := Nat.cast_nonneg _

theorem funds_le (P : Node) : funds P ≤ lag P.gap := by
  rw [funds]
  split
  · exact lag_pos _
  exact Nat.cast_le.mpr (credit_le _)

theorem prob : down+up=1 ∧ 0 < down ∧ 0 < up ∧ down-up=1/1000000 := by
  norm_num [down,up,bias]

def toll (j : ℕ) : ℝ := 2+4*(lag j+lag (j+2))

def back : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, j => (toll j+up*back n (j+1))/down

def slope (G j : ℕ) := back (G-j) j

theorem slope_eq (h : j < G) :
    down*slope G j-up*slope G (j+1) = toll j := by
  unfold slope
  rw [show G-j = G-(j+1)+1 by omega,back,mul_div_cancel₀ _ prob.2.1.ne']
  ring

theorem slope_pos (G j : ℕ) : 0 ≤ slope G j := by
  unfold slope
  generalize G-j = k
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    rw [back]
    have a := prob.2.1
    have b := prob.2.2.1
    have c := ih (j+1)
    have d : 0 ≤ toll j := by unfold toll; linarith [lag_pos j,lag_pos (j+2)]
    positivity

theorem slope_bound (h : Limits G J) (j : ℕ) :
    slope G j ≤ 10000000*J := by
  have a : (1:ℝ) ≤ J := by exact_mod_cast h.pos
  unfold slope
  generalize e : G-j = k
  induction k generalizing j with
  | zero => rw [back]; positivity
  | succ k ih =>
    have w := ih (j+1) (by omega)
    have u := h.bound j (by omega)
    have v := h.bound (j+2) (by omega)
    rw [back,div_le_iff₀ prob.2.1,toll]
    norm_num [up,down,bias]
    linarith only [a,u,v,w]

end
end ConjectureLab.Collatz.LinearSync
