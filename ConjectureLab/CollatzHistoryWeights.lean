module

public import ConjectureLab.CollatzHistoryBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the balance weights on both sides of a vertex
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

/-- An odd input is counted at the beginning of its edge. -/
def charge (x : ℕ) := if x%2 = 0 then 0 else survival x

theorem charge_nonneg (x : ℕ) : 0 ≤ charge x := by
  rw [charge]
  split
  · exact le_rfl
  exact (survival_bounds x).1

theorem charge_eq (x : ℕ) : charge x = 3 * (mark x - mark (shortcut x)) := by
  have p : Path 1 (oddSteps 1 x) x (shortcut x) := ⟨rfl,rfl⟩
  rw [charge,mark_path p,mark,← gain_balance p]
  have f := congrArg (fun y => y * survival (shortcut x)) (one_edge x)
  split_ifs at f ⊢ <;> linarith only [f]

theorem mark_limit (p : 0 < z) (a : InjectiveOrbit z) :
    Tendsto (fun i => mark (orbit shortcut i z)) atTop (nhds 0) := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℤ)).comp (odd_tends p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((left_limit p a).comp (tendsto_neg_atTop_atBot.comp h))
    (fun i => (mark_pos _).le) (mark_tail p)

theorem future (p : 0 < z) (a : InjectiveOrbit z) :
    HasSum (fun i => charge (orbit shortcut i z)) (3 * mark z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => charge_nonneg _)]
  have h := ((mark_limit p a).const_sub (mark z)).const_mul 3
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [sum_range_succ,charge_eq,← ih,shortcut_orbit_add j 1]
    change 3 * (mark z - mark (shortcut (orbit shortcut j z))) = _
    ring

theorem History.past (h : History z w) :
    HasSum (fun i => charge (w (i+1))) (3 * (reward w - mark z)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => charge_nonneg _)]
  refine ((h.reward_limit.sub_const (mark z)).const_mul 3).congr'
    (Eventually.of_forall fun j => ?_)
  dsimp
  induction j with
  | zero => simp [h.start]
  | succ j ih =>
    rw [sum_range_succ,charge_eq,h.step,← ih]
    ring

def weightSum (z : ℕ) (w : ℕ → ℕ) : ℝ :=
  (∑' i, charge (orbit shortcut i z)) + ∑' i, charge (w (i+1))

theorem History.weight_eq (h : History z w) (a : InjectiveOrbit z) :
    weightSum z w = 3 * reward w := by
  have u := h.target
  rw [weightSum,(future (by omega) a).tsum_eq,h.past.tsum_eq]
  ring

end
end ConjectureLab.Collatz.Histories
