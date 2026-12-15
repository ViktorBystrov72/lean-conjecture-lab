module

public import ConjectureLab.CollatzSyncWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging the positive levels to returns with equal counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def home (P : Node) := mark (P.gap = 0 ∧ P.x ≠ P.y)

theorem home_nonneg (P : Node) : 0 ≤ home P := mark_nonneg _

theorem home_time (t : ℕ) : zeroTime t ≤ spent t edge home := by
  apply (spent t edge).mono
  intro P
  exact mark_mono fun h => ⟨h.1,fun e => h.2 (congrArg (·%2) e)⟩

theorem home_live {P : Node} (h : P.gap = 0) : live P = home P := by
  rw [live_eq,home,h]
  simp

theorem cost_cover (t : ℕ) (P : Node) :
    cost P ≤ home P + (∑ i ∈ range t, weight (i+1)*here (i+1) P) + weight t := by
  have h (i : ℕ) (_ : i ∈ range t) : 0 ≤ weight (i+1)*here (i+1) P :=
    mul_nonneg (weight_pos _).le (mark_nonneg _)
  have q := sum_nonneg h
  have b := mul_le_mul_of_nonneg_left (live_le P) (weight_pos P.gap).le
  rw [mul_one] at b
  rw [cost]
  rcases Nat.eq_zero_or_pos P.gap with e|e
  · rw [home_live e,e,weight_one,one_mul]
    linarith only [q,weight_pos t]
  rcases le_or_gt P.gap t with l|l
  · obtain ⟨i,r⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    have a := single_le_sum h (mem_range.mpr (show i<t by omega))
    change P.gap = i+1 at r
    rw [here,yes r,mul_one,← r] at a
    linarith only [a,b,home_nonneg P,weight_pos t]
  exact b.trans ((weight_anti l.le).trans (le_add_of_nonneg_left (add_nonneg (home_nonneg P) q)))

theorem spent_const (P : Node) (t : ℕ) (r : ℝ) :
    spent t P (fun _ => r) = t*r := by
  rw [spent_eq]
  simp [walk_const]

theorem cost_total (t : ℕ) :
    spent t edge cost ≤ spent t edge home + 160000*(zeroTime t+1) := by
  have h := (spent t edge).mono (cost_cover t)
  rw [Mass.plus,Mass.plus,spent_const,Mass.sum _ _ (fun i Q => weight (i+1)*here (i+1) Q)] at h
  simp only [Mass.scale] at h
  linarith only [h,weighted_total t]

theorem energy_control (t : ℕ) :
    spent t edge energy ≤ 8100000*(spent t edge home+1) := by
  linarith only [energy_sum t,cost_total t,home_time t,zero_nonneg t]

end
end ConjectureLab.Collatz.Synchronization
