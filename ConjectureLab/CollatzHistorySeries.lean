module

public import ConjectureLab.CollatzHistoryMaximum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The optimal series of odd suffix slopes has infinitely many positive terms
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

/-- The input of the newly prepended edge contributes its slope when odd. -/
def term (w : ℕ → ℕ) (i : ℕ) : ℝ :=
  if w (i+1) % 2 = 0 then 0 else slope w (i+1)

theorem term_nonneg (w : ℕ → ℕ) (i : ℕ) : 0 ≤ term w i := by
  rw [term]
  split
  · exact le_rfl
  exact (gain_pos _ _).le

theorem one_edge (x : ℕ) :
    3 * score (oddSteps 1 x) 1 x (shortcut x) =
      if x%2=0 then 0 else gain 1 (oddSteps 1 x) := by
  by_cases e : x%2=0
  · have q : 2*(shortcut x:ℝ) = x := by
      exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x = x)
    norm_num [oddSteps,score,e,gain]
    linarith only [q]
  have q : 2*(shortcut x:ℝ) = 3*x+1 := by
    exact_mod_cast (by simp [shortcut,e]; omega : 2*shortcut x = 3*x+1)
  norm_num [oddSteps,score,e,gain]
  linarith only [q]

theorem History.contribution (h : History z w) (i : ℕ) :
    3 * credit w (i+1) = 3 * credit w i + term w i := by
  have r := one_edge (w (i+1))
  rw [h.step] at r
  rw [h.credit_succ,term,h.slope_succ]
  split_ifs at r ⊢ <;> linarith only [congrArg (fun x : ℝ => slope w i * x) r]

theorem History.partial_sum (h : History z w) (m : ℕ) :
    ∑ i ∈ range m, term w i = 3 * credit w m := by
  induction m with
  | zero => simp [credit_zero]
  | succ m ih => rw [sum_range_succ,ih,h.contribution]

theorem History.series (h : History z w) : HasSum (term w) (3 * value w) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (term_nonneg w)]
  exact (h.credit_limit.const_mul 3).congr'
    (Eventually.of_forall fun i => (h.partial_sum i).symm)

theorem History.unbounded_odds (h : History z w) (e : value w = ceiling z) (m : ℕ) :
    ∃ i ≥ m, w (i+1) % 2 = 1 := by
  by_contra! b
  have r (j : ℕ) : credit w (m+j) = credit w m := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have v := h.contribution (m+j)
      have f := b (m+j) (by omega)
      rw [term,ite_eq_left (show w (m+j+1)%2=0 by omega),ih] at v
      rw [← Nat.add_assoc]
      linarith only [v]
  have g := (tendsto_add_atTop_iff_nat m).mpr h.credit_limit
  have l : value w = credit w m := tendsto_nhds_unique g
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => by dsimp; rw [add_comm j m,r]))
  exact (h.strict m).ne (l.symm.trans e)

end
end ConjectureLab.Collatz.Histories
