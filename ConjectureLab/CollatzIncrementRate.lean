module

public import ConjectureLab.CollatzIncrementWitness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative increases attached to surviving starts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- At index d, compare the optima at depths d and d+1. -/
def Live (d x : ℕ) : Prop := 1 < x ∧ ¬2 ∣ x ∧ ¬Drop (d+1) x

def increment (d x : ℕ) : ℝ := value d (grow x) - 3*x

def rate (d x : ℕ) : ℝ :=
  if Live d x then max 0 (increment d x / x) else 0

theorem Live.pos (h : Live d x) : 0 < x := lt_trans zero_lt_one h.1

theorem Live.down (h : Live d x) (l : i ≤ d) : Live i x :=
  ⟨h.1,h.2.1,fun b => h.2.2 (b.later h.pos (Nat.succ_le_succ l))⟩

theorem increment_le (o : ¬2 ∣ x) (d : ℕ) : increment d x ≤ 1 := by
  have b := value_upper d (grow x)
  rw [grow_odd (by omega : x%2=1)] at b
  push_cast at b
  rw [increment,grow_odd (by omega : x%2=1)]
  linarith only [b]

theorem rate_nonneg (d x : ℕ) : 0 ≤ rate d x := by
  rw [rate]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem rate_live (h : 0 < rate d x) : Live d x := by
  by_contra a
  simp [rate,a] at h

theorem rate_le (d x : ℕ) : rate d x ≤ 1 / x := by
  rw [rate]
  split
  next h =>
    exact max_le (by positivity) (div_le_div_of_nonneg_right (increment_le h.2.1 _) (by positivity))
  positivity

theorem rate_steps (x : ℕ) : Antitone (fun d => rate d x) := by
  intro i j h
  change rate j x ≤ rate i x
  by_cases l : Live j x
  · have a := value_steps (show 0 < grow x from positive l.pos 1) h
    rw [rate,rate,ite_eq_left l,ite_eq_left (l.down h)]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub a le_rfl) (by positivity))
  rw [rate,ite_eq_right l]
  exact rate_nonneg i x

end
end ConjectureLab.Collatz.Increments
