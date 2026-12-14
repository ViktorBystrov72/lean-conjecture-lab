module

public import ConjectureLab.CollatzDescentSieve
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# What remains after all stages of the sieve

The critical series dominates every finite stage. For each
fixed start the summand stabilizes, including at a cycle
minimum. This identifies the limit of the sieve exactly.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Classical

def FixedFloor (x : ℕ) : Prop := 1 < x ∧ ∀ i, x ≤ orbit shortcut i x

def atom (x : ℕ) : ℝ := if FixedFloor x then (x:ℝ)^(-exponent) else 0

def witnessMass := ∑' x, atom x

def current (n x : ℕ) := if x < 2^n then active n x else 0

theorem atom_nonneg (x : ℕ) : 0 ≤ atom x := by
  unfold atom
  split <;> positivity

theorem current_bound (n x : ℕ) : ‖current n x‖ ≤ criticalWeight x := by
  rw [Real.norm_eq_abs,current]
  split
  · rw [abs_of_nonneg (active_nonneg _ _)]
    exact active_le _ _
  rw [abs_zero]
  exact weight_nonneg _

theorem permanent (x : ℕ) : ∀ᶠ n in atTop, current n x = atom x := by
  by_cases p : FixedFloor x
  · filter_upwards [bit_limit.eventually (eventually_gt_atTop x)] with n l
    rw [current,ite_eq_left l,atom,ite_eq_left p]
    exact active_eq p.1 l (fun i _ => p.2 i)
  rw [atom,ite_eq_right p]
  by_cases b : 1 < x
  · obtain ⟨i,l⟩ := not_forall.mp (fun e => p ⟨b,e⟩)
    filter_upwards [eventually_ge_atTop i] with n h
    have a : ¬ x ≤ valley n x := fun w => l (stays_valley.mpr w i h)
    simp [current,active,a]
  exact Eventually.of_forall (fun n => by simp [current,active,b])

theorem atom_sum : Summable atom := by
  refine Summable.of_nonneg_of_le atom_nonneg ?_ weight_ok
  intro x
  obtain ⟨n,h⟩ := (permanent x).exists
  have e := current_bound n x
  rwa [h,Real.norm_eq_abs,abs_of_nonneg (atom_nonneg x)] at e

theorem current_sum (n : ℕ) :
    ∑' x, current n x = ∑ x ∈ range (2^n), active n x := by
  rw [tsum_eq_sum (s := range (2^n)) (fun x h => by simp [current,mt mem_range.mpr h])]
  exact sum_congr rfl fun _ h => ite_eq_left (mem_range.mp h)

theorem sieve_limit : Tendsto sieve atTop (nhds witnessMass) := by
  have h : Tendsto (fun n => ∑' x, current n x) atTop (nhds witnessMass) := by
    exact tendsto_tsum_of_dominated_convergence (f := current) (g := atom) weight_ok
      (fun x => tendsto_const_nhds.congr' ((permanent x).mono fun _ e => e.symm))
      (Eventually.of_forall current_bound)
  have a := h.add allowance_limit
  rw [add_zero] at a
  exact a.congr' (Eventually.of_forall fun n => by rw [current_sum]; rfl)

theorem witness_lower (n : ℕ) : witnessMass ≤ sieve n :=
  sieve_anti.le_of_tendsto sieve_limit n

end
end Descent
end ConjectureLab.Collatz
