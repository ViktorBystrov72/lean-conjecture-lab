module

public import ConjectureLab.CollatzHarmonicRows
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The limiting weight at each start

The data of a finite depth retain a fixed start eventually
exactly when it is the least representative of a primitive
class. Its limiting contribution is the balance weight.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

open Classical in
def atom (x : ℕ) : ℝ := if Head x then survival x else 0

theorem atom_nonneg (x : ℕ) : 0 ≤ atom x := by
  unfold atom
  split
  · exact (survival_bounds _).1
  · exact le_rfl

theorem Head.active (h : Head x) : ∀ᶠ d in atTop, Active d x := by
  apply (eventually_ge_atTop x).mono
  intro d l
  exact (h.leader d).active (l.trans_lt Nat.lt_two_pow_self)

theorem inactive (h : ¬Head x) : ∀ᶠ d in atTop, ¬Active d x := by
  rw [head_iff] at h
  push Not at h
  obtain ⟨i,a⟩ := h
  exact (eventually_ge_atTop i).mono fun _ l ⟨_,c⟩ => a (c.leader.earlier l)

theorem term_limit (x : ℕ) : Tendsto (fun d => term d x) atTop (nhds (atom x)) := by
  classical
  by_cases h : Head x
  · rw [atom,ite_eq_left h]
    exact (weight_limit h.prim.pos).congr' (h.active.mono fun d a => by
      change weight d x = term d x
      rw [term,ite_eq_left a])
  rw [atom,ite_eq_right h]
  exact tendsto_const_nhds.congr' ((inactive h).mono fun d a => by
    change (0:ℝ) = term d x
    rw [term,ite_eq_right a])

theorem atom_le (x : ℕ) : atom x ≤ envelope x :=
  le_of_tendsto (term_limit x) (Eventually.of_forall fun d => term_le d x)

theorem atom_sum : Summable atom :=
  Summable.of_nonneg_of_le atom_nonneg atom_le envelope_summable

def massLimit := ∑' x, atom x

theorem mass_nonnegative : 0 ≤ massLimit := tsum_nonneg atom_nonneg

theorem mass_bounded : massLimit ≤ 1300 :=
  le_of_tendsto atom_sum.hasSum.tendsto_sum_nat (Eventually.of_forall fun n =>
    (sum_le_sum (s := range n) fun x _ => atom_le x).trans (envelope_sum _))

theorem atom_bound (x : ℕ) : atom x ≤ massLimit :=
  atom_sum.le_tsum x (fun _ _ => atom_nonneg _)

theorem row_limit : Tendsto row atTop (nhds massLimit) := by
  rw [show row = fun d => ∑' x, term d x from funext row_eq]
  apply tendsto_tsum_of_dominated_convergence envelope_summable term_limit
  exact Eventually.of_forall fun d x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg _ _)]
    exact term_le _ _

end
end OddMass
end ConjectureLab.Collatz
