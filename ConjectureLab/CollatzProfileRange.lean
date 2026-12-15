module

public import ConjectureLab.CollatzProfileAccumulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable limits with only finitely many accumulation points above each positive threshold
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {l : ℝ}

theorem limit_countable : {l | LimitValue l}.Countable := by
  apply ((Set.countable_singleton (0:ℝ)).union
    ((Set.countable_range summit).union (Set.countable_range mark))).mono
  intro l h
  rcases marks.mp h with rfl|⟨n,_,_,e⟩|⟨x,_,_,_,e⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨n,e.symm⟩)
  exact Or.inr (Or.inr ⟨x,e.symm⟩)

theorem finite_above (p : 0 < l) : {r | l ≤ r ∧ Accumulated r}.Finite := by
  obtain ⟨k,h⟩ := choose_floor p
  refine ((range (2*32^k)).finite_toSet.image summit).subset ?_
  rintro r ⟨b,a⟩
  obtain ⟨n,f,_,_,q⟩ := a.locate (h.trans_le b)
  exact ⟨n,f,q.symm⟩

theorem portion_gap (a : z ∉ periodicPoints) (d : ℕ) :
    portion d z ≤ 1 ∧ 1 ≤ 3*(1-portion d z)^2 := by
  by_cases u : 3 ∣ z
  · norm_num [portion,u]
  rcases Nat.eq_zero_or_pos d with rfl|r
  · norm_num [portion,correction]
  rw [portion_eq d u]
  have p := unit_pos u
  refine ⟨(div_le_one p).mpr (correction_bounds r u).2.le,?_⟩
  rw [one_sub_div p.ne',div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact (finite_gap r u a).le

theorem LimitValue.bound (h : LimitValue l) : 1 ≤ 3*(1-l)^2 ∧ l < 3/7 := by
  obtain ⟨Y,D,_,q,f⟩ := h
  have u : l ≤ 1 := le_of_tendsto f
    (Eventually.of_forall fun i => (portion_gap (q i) _).1)
  have b : 1 ≤ 3*(1-l)^2 := ge_of_tendsto (((f.const_sub 1).pow 2).const_mul 3)
    (Eventually.of_forall fun i => (portion_gap (q i) _).2)
  refine ⟨b,?_⟩
  have := below_three_sevenths (z:=1) (by decide) (c:=l)
    (by simpa using u) (by simpa using b)
  simpa using this

theorem no_escape : NoEscape ↔ ∀ l, LimitValue l → l = 0 := by
  constructor
  · intro r l e
    rcases classification.mp e with h|⟨n,p,a,_⟩
    · exact h
    exact (r n p a).elim
  intro h n p a
  exact (summit_range p).1.ne' (h _ (of_summit p a))

end
end ConjectureLab.Collatz.Profiles
