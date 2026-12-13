module

public import ConjectureLab.CollatzMidpointWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A positive orbit with no nonzero displacement

In every escaping component there is a maximum of the balance
weight. A maximum cannot be the middle start of a nontrivial triple.
Every repeating orbit admits a triple obtained by using its lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

/-- The only simultaneous displacement is the origin. -/
def Isolated (n : ℕ) := ∀ t u, Match n t u → t = 0 ∧ u = 0

theorem outer_bound (h : 1 ≤ (B:ℝ)*survival n) (l : survival n ≤ survival x) :
    x < B := by
  have le : 1 ≤ (B:ℝ)*(1/((x:ℝ)+1)) :=
    h.trans (mul_le_mul_of_nonneg_left (l.trans (survival_bounds x).2) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul] at le
  exact_mod_cast (show (x:ℝ) < B by linarith only [le])

theorem threshold (pn : 0 < n) (inj : InjectiveOrbit n)
    (l : ((n:ℝ)+1)*Real.exp 1300 ≤ B) : 1 ≤ (B:ℝ)*survival n := by
  have p : 0 < ((n:ℝ)+1)*Real.exp 1300 := by positivity
  have h : (((n:ℝ)+1)*Real.exp 1300)⁻¹ ≤ survival n :=
    le_ciInf fun t => inv_anti₀ (adjusted_pos t n) (inj.adjusted_bound pn t)
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ (p.trans_le l)).mp ((inv_anti₀ p l).trans h)

theorem some_threshold (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ B : ℕ, 1 ≤ (B:ℝ)*survival n := by
  obtain ⟨B,h⟩ := exists_nat_gt (((n:ℝ)+1)*Real.exp 1300)
  exact ⟨B,threshold pn inj h.le⟩

theorem lap_match (h : Same (orbit grow u n) (2^t*n)) : Match n t u :=
  ⟨saves_iff.mpr ⟨_,h⟩,_,h⟩

theorem Isolated.escape (f : Isolated n) (pn : 0 < n) : InjectiveOrbit n := by
  by_contra h
  obtain ⟨t,u,p,_,s⟩ := (repetition pn).mp h
  exact p.ne' (f _ _ (lap_match s)).1

theorem isolated_of_max (pn : 0 < n) (w : 0 < survival n)
    (mx : ∀ x, 0 < x → Linked n x → survival x ≤ survival n) : Isolated n := by
  intro t u h
  obtain ⟨x,px,e,f⟩ := h.outer pn
  by_contra bad
  have l := mx x px e
  rw [f] at l
  exact (lt_mul_of_one_lt_left w (factor_gt (show 0 < t+u by omega))).not_ge l

theorem maximal (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ x, 0 < x ∧ Linked n x ∧ survival n ≤ survival x ∧
      (∀ y, 0 < y → Linked n y → survival y ≤ survival x) ∧ Isolated x := by
  classical
  obtain ⟨B,h⟩ := some_threshold pn inj
  let s := (range B).filter fun x => 0 < x ∧ Linked n x
  have hn : n ∈ s := mem_filter.mpr ⟨mem_range.mpr (outer_bound h le_rfl),pn,Linked.refl _⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image s survival ⟨n,hn⟩
  obtain ⟨_,px,e⟩ := mem_filter.mp hx
  have l := mx _ hn
  have top : ∀ y, 0 < y → Linked n y → survival y ≤ survival x := by
    intro y py a
    rcases le_total (survival y) (survival n) with r|r
    · exact r.trans l
    exact mx y (mem_filter.mpr ⟨mem_range.mpr (outer_bound h r),py,a⟩)
  exact ⟨x,px,e,l,top,isolated_of_max px (((survival_positive_iff pn).mpr inj).trans_le l)
    (fun y py f => top y py (e.trans f))⟩

theorem no_escape_iff :
    NoEscape ↔ ∀ n, 0 < n → ∃ t u, 0 < t ∧ 0 < u ∧ Match n t u := by
  constructor
  · intro no n pn
    obtain ⟨t,u,p,q,s⟩ := (repetition pn).mp (no n pn)
    exact ⟨t,u,p,q,lap_match s⟩
  intro all n pn inj
  obtain ⟨x,px,_,_,_,f⟩ := maximal pn inj
  obtain ⟨t,u,p,_,a⟩ := all x px
  exact p.ne' (f _ _ a).1

theorem no_escape_iff_none : NoEscape ↔ ∀ n, 0 < n → ¬Isolated n := by
  refine ⟨fun no n pn h => no n pn (h.escape pn),fun h n pn inj => ?_⟩
  obtain ⟨x,px,_,_,_,f⟩ := maximal pn inj
  exact h x px f

end
end Midpoints
end ConjectureLab.Collatz
