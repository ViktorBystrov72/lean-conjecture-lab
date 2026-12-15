module

public import ConjectureLab.CollatzIncrementSearch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact equality at the reciprocal upper bound
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem full_iff (p : 0 < x) : rate d x = 1 / x ↔ Live d x ∧ ¬Drop d (grow x) := by
  have v : 0 < (x:ℝ) := by exact_mod_cast p
  have q : 0 < 1 / (x:ℝ) := by positivity
  constructor
  · intro h
    have l := rate_live (q.trans_eq h.symm)
    have a : 0 < increment d x / x := by
      rw [← h,rate,ite_eq_left l,lt_max_iff] at q
      exact q.resolve_left (lt_irrefl _)
    rw [rate,ite_eq_left l,max_eq_right a.le,div_left_inj₀ v.ne'] at h
    refine ⟨l,unchanged.mp ?_⟩
    rw [increment] at h
    have e : (grow x : ℝ) = 3*x+1 := by
      exact_mod_cast grow_odd (show x%2=1 by have := l.2.1; omega)
    linarith only [h,e]
  rintro ⟨l,b⟩
  rw [rate,ite_eq_left l,increment,unchanged.mpr b,
    grow_odd (show x%2=1 by have := l.2.1; omega)]
  push_cast
  rw [add_sub_cancel_left,max_eq_right q.le]

/-- Smaller sources can be ruled out at any earlier level. -/
def Cleared (d n : ℕ) : Prop := ∀ x < n, 1 < x → ¬2 ∣ x → Drop (d+1) x

theorem Cleared.later (c : Cleared i n) (l : i ≤ d) : Cleared d n :=
  fun x u v o => (c x u v o).later (by omega) (Nat.succ_le_succ l)

theorem Cleared.bound (c : Cleared d n) (pn : 0 < n) (h : 0 < rate d x) :
    n ≤ x ∧ rate d x ≤ 1 / n := by
  obtain ⟨a,o,f⟩ := rate_live h
  have l : n ≤ x := le_of_not_gt fun b => f (c x b a o)
  refine ⟨l,(rate_le d x).trans ?_⟩
  exact one_div_le_one_div_of_le (by exact_mod_cast pn) (by exact_mod_cast l)

theorem Cleared.equality (c : Cleared d n) (p : 0 < n) :
    maximum d = 1 / n ↔ Live d n ∧ ¬Drop d (grow n) := by
  obtain ⟨x,_,m,_⟩ := maximum_spec d
  have a := c.bound p ((maximum_pos d).trans_eq m)
  rw [← full_iff p]
  constructor
  · intro e
    have b : 1 / (n:ℝ) ≤ 1 / (x:ℝ) := (e.symm.trans m).trans_le (rate_le d x)
    have f := (one_div_le_one_div (by exact_mod_cast p : 0 < (n:ℝ))
      (by exact_mod_cast p.trans_le a.1 : 0 < (x:ℝ))).mp b
    have u : x = n := le_antisymm (by exact_mod_cast f) a.1
    exact (u ▸ m.symm).trans e
  intro h
  exact le_antisymm (m.trans_le a.2) (h.symm.trans_le (rate_bound d n))

end
end ConjectureLab.Collatz.Increments
