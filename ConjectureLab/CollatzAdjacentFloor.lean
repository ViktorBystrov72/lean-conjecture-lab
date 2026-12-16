module

public import ConjectureLab.CollatzAdjacentStep
public import ConjectureLab.CollatzLadderFloor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A minimum bound from the 45-window exponential moment

The only external input to the last theorem is an explicit upper bound
on the exponential moment. The preceding result states the necessary
violation of that bound for a cycle above the specified floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real Periods

namespace Adjacent

variable {Y T : ℕ → ℕ} {n : ℕ} {R : ℝ}

theorem compare_charge (h : ∀ i, 2^71 ≤ Y i) (p : 0 ≤ R) (n : ℕ) :
    3*R*(∑ i ∈ range n, charge (Y i)) ≤ ∑ i ∈ range n, weight R Y i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have a : (0:ℝ) < Y i := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (h i))
  rw [weight,le_div_iff₀ a]
  have c := (charge_bounds (show 10000 ≤ Y i by have := h i; omega)).2.2
  linarith only [mul_le_mul_of_nonneg_left c p]

def scale : ℝ := 13733141/10^6 * 2^71

def moment (Y : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range 137528045312, exp (5 * log 2 * (window 45 (weight scale Y) i - 2862/100))

theorem moment_lower (r : Run Y T) (h : ∀ i, 2^71 ≤ Y i)
    (s : Function.Periodic Y 137528045312)
    (g : gap 217976794617 137528045312 = ∑ i ∈ range 137528045312, charge (Y i)) :
    137528045312 < moment Y := by
  have p : 0 ≤ scale := by unfold scale; positivity
  have pos : 0 ≤ 5 * log 2 := by linarith only [log_two_gt_d9]
  have f := compare_charge h p 137528045312
  rw [← g] at f
  have l := (cost_box (i:=2) (j:=1) (t:=217976794617) (d:=137528045312) rfl rfl).1
  push_cast at l
  have a : 13733141/10^6 * 3*(23902553858 - 10890332519*2) ≤
      ∑ i ∈ range 137528045312, weight scale Y i := by
    unfold scale at *
    linarith only [l,f]
  by_contra! u
  have b := reciprocal r h s p (a:=2862/100) pos (by simpa only [moment,Nat.cast_ofNat] using u)
  push_cast at b
  unfold cost at b
  linarith only [b,mul_le_mul_of_nonneg_left a pos,log_two_gt_d9,log_two_lt_d9,log_three_gt_d9]

/-- The 45-window bound used in the paper, restricted to one fixed scale.
The arithmetic upper estimate for this moment is an external input. -/
def MomentBound : Prop :=
  ∀ Y T : ℕ → ℕ, Run Y T → Function.Periodic Y 137528045312 →
    Set.InjOn Y (range 137528045312) → (∀ i, scale ≤ (Y i:ℝ)) →
    moment Y ≤ 137528045312

end Adjacent

open Adjacent

variable {x m : ℕ}

/-- A cycle at the proposed floor violates the exponential-moment bound. -/
theorem High.adjacent_moment (a : High m x 355504839929)
    (p : 13733141*2^71 ≤ 10^6*m) (e : orbit step 355504839929 x = x) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ Function.Periodic Y 137528045312 ∧
      Set.InjOn Y (range 137528045312) ∧ (∀ i, scale ≤ (Y i:ℝ)) ∧
      137528045312 < moment Y := by
  have v : 2^71 ≤ m := by omega
  have high : High (2^71) x 355504839929 := fun i hi => v.trans (a i hi)
  obtain ⟨Y,T,r,h,inj,s,g,_⟩ := a.ordered_lap (by omega) (high.long_counts e)
    (by decide) e (high.simple_lap e)
  have q (i : ℕ) : m ≤ Y i := by rw [← (r.follow i).1]; exact h _
  refine ⟨Y,T,r,s,inj,?_,moment_lower r (fun i => v.trans (q i)) s g⟩
  intro i
  have b : 13733141*(2:ℝ)^71 ≤ 10^6*m := by exact_mod_cast p
  unfold scale
  linarith only [b,Nat.cast_le (α:=ℝ) |>.mpr (q i)]

theorem High.adjacent_floor (a : High m x 355504839929)
    (e : orbit step 355504839929 x = x) (external : MomentBound) :
    10^6*m < 13733141*2^71 := by
  by_contra! p
  obtain ⟨Y,T,r,s,inj,h,u⟩ := a.adjacent_moment p e
  exact (external Y T r s inj h).not_gt u

end
end ConjectureLab.Collatz.Returns
