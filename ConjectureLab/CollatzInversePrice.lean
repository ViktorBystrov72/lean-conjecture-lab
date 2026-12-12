module

public import ConjectureLab.CollatzCostReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cost of the four-digit inverse rule

The integer potential is in units of 1/39. Multiplication by
2048 clears the probabilities in the one-step price. At every
residue modulo 27, the sum for the three possible new digits is
at most 478060 in the resulting units.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

def tariff (x : ℕ) : ℕ :=
  39*gap true x + bias (child true x) +
    2047*(39*gap false x + bias (child false x))

def fee (x : ℕ) : ℝ := (tariff x:ℝ) - 2048*bias x

set_option maxHeartbeats 1500000 in
private theorem checked :
    ∀ r : Fin 27, tariff r + tariff (r+27) + tariff (r+54) ≤
      478060 + 2048*(bias r + bias (r+27) + bias (r+54)) := by
  decide +kernel

theorem fee_local : Local 4 fee := by
  have h (x i : ℕ) : bias (x+27*i) = bias x := by simp [bias]
  intro x i
  rw [show (3:ℕ)^4=81 by rfl]
  have b (c : Bool) : bias (child c (x+81*i)) = bias (child c x) := by
    rw [child_add,mul_assoc,h]
  have a : bias (x+81*i) = bias x := by rw [show 81*i=27*(3*i) by omega,h]
  simp only [fee,tariff,b,a,gap_add]

theorem fee_ceiling : Ceiling 1 159360 fee := by
  refine ⟨fee_local,fun x => ?_⟩
  have h := checked ⟨x%27,by omega⟩
  let y := x%27
  have calc' : tariff y + tariff (y+27) + tariff (y+54) ≤
      478060 + 2048*(bias y + bias (y+27) + bias (y+54)) := h
  have t : (tariff y:ℝ)+tariff (y+27)+tariff (y+54) ≤
      478060+2048*(bias y+bias (y+27)+(bias (y+54):ℝ)) := by exact_mod_cast calc'
  have rep : cell 3 1 fee x = cell 3 1 fee y :=
    (cell_local (show Local (3+1) fee from fee_local)).congr (Nat.mod_modEq _ _).symm
  rw [rep,cell]
  norm_num [sum_range_succ,fee]
  linarith only [t]

theorem fee_bounds (x : ℕ) : -500000 ≤ fee x ∧ fee x ≤ 1000000 := by
  have low : (bias x:ℝ) ≤ 206 := by exact_mod_cast bias_le x
  have high : (tariff x:ℝ) ≤ 1000000 := by
    suffices tariff x ≤ 1000000 by exact_mod_cast this
    unfold tariff
    have := (rule true x).2.1
    have := (rule false x).2.1
    have := bias_le (child true x)
    have := bias_le (child false x)
    omega
  unfold fee
  constructor <;> linarith only [high,low,Nat.cast_nonneg (α := ℝ) (bias x),
    Nat.cast_nonneg (α := ℝ) (tariff x)]

def meanGap (x : ℕ) : ℝ := ((gap true x:ℝ) + 2047*gap false x)/2048
def potential (x : ℕ) : ℝ := 2048*(bias x:ℝ)

theorem fee_formula (x : ℕ) :
    fee x = 79872*meanGap x + next potential x - potential x := by
  unfold fee meanGap next potential tariff
  push_cast
  ring


theorem price_total (d x : ℕ) :
    avg d (fun w => (price w x:ℝ)) = total d meanGap x := by
  induction d with
  | zero => simp [avg_zero,price,total]
  | succ d ih =>
    have eq (w : Word d) (b : Bool) :
        price (n := d+1) (Fin.cons b w) x = price w x + gap b (endpt w x) := by
      simp [price]
    rw [avg_next]
    have step (w : Word d) :
        ((price (n := d+1) (Fin.cons true w) x : ℝ)
           + 2047*price (n := d+1) (Fin.cons false w) x) / 2048 =
        (price w x:ℝ) + meanGap (endpt w x) := by
      rw [eq,eq,meanGap]
      push_cast
      ring
    simp_rw [step]
    rw [avg_add,ih,total,total,sum_range_succ]
    rfl

theorem fee_total (d x : ℕ) :
    total d fee x =
    79872 * avg d (fun w => (price w x:ℝ)) + walk d potential x - potential x := by
  have eq (t : ℕ) : walk t fee x =
      79872*walk t meanGap x + (walk (t+1) potential x - walk t potential x) := by
    rw [walk_succ]
    simp only [walk,fee_formula,avg_sub,avg_add,avg_mul]
    ring
  rw [price_total,total,total]
  simp_rw [eq]
  rw [sum_add_distrib,← mul_sum,sum_range_sub (fun i => walk i potential x),walk_zero]
  ring

theorem mean_price :
    ∃ C : ℝ, ∀ d x, 79872 * avg d (fun w => (price w x:ℝ)) ≤ 159361*d+C := by
  obtain ⟨C,h⟩ := fresh_bound fee_ceiling (fun x => (fee_bounds x).1)
    (fun x => (fee_bounds x).2)
  refine ⟨C+500000,fun d x => ?_⟩
  have v := h d x
  rw [fee_total] at v
  have low : 0 ≤ walk d potential x :=
    walk_nonneg (fun y => by unfold potential; positivity) d x
  have hi : potential x ≤ 500000 := by
    unfold potential
    linarith only [show (bias x:ℝ) ≤ 206 by exact_mod_cast bias_le x]
  linarith only [v,low,hi]

end
end Routing
end ConjectureLab.Collatz
