module

public import ConjectureLab.CollatzLinearRouteChoices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appending a collection of disjoint branches at prescribed times
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {s q L U N Z : ℕ}

def Many (b d t N : ℕ) : Prop :=
  ∀ z, ¬3 ∣ z → ∀ x : ℕ, ∃ S : Finset ℕ, N ≤ S.card ∧
    ∀ y ∈ S, y ≡ x [MOD 3^b] ∧ Inverse t d y z

def Band (b d L U N : ℕ) := ∀ t, L ≤ t → t ≤ U → Many b d t N

theorem next_band (h : Band b d L U N) (p : 1 ≤ q) (a : q ≤ 8)
    (g : L+6*q ≤ U) :
    Band b (d+1) (L+(6*q+2)) (U+(109-6*q)) (2*q*N) := by
  intro t l u z hz x
  let s := max 2 (t-U-1)
  let k := fun i => t-exponent s z i
  have lim (i : ℕ × Bool) (hi : i ∈ labels q) :
      L ≤ k i ∧ k i ≤ U ∧ 3 ≤ exponent s z i ∧ exponent s z i ≤ 108 ∧
        k i + exponent s z i=t := by
    have m := span_branch (mem_range.mp (mem_product.mp hi).1) s z i.2
    change s < exponent s z i ∧ exponent s z i ≤ s+6*q at m
    unfold k s at *
    omega
  choose! F c r using fun i (hi : i ∈ labels q) =>
    h _ (lim i hi).1 (lim i hi).2.1 (branch s z i) (Routing.child_unit _ _) x
  have dis : (labels q : Set (ℕ × Bool)).PairwiseDisjoint F := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro y yi yj
    have v := (r i hi y yi).2.higher.1
    have w := (r j hj y yj).2.higher.1
    rcases lt_trichotomy (k i) (k j) with e|e|e
    · exact odd_deadline e v w (Routing.child_odd _ _)
    · have := (lim i hi).2.2.2.2
      have := (lim j hj).2.2.2.2
      exact ne (exponent_inj s z (by omega))
    exact odd_deadline e w v (Routing.child_odd _ _)
  refine ⟨(labels q).biUnion F,?_,?_⟩
  · rw [card_biUnion dis]
    apply le_trans _ (sum_le_sum c)
    simp [labels,card_product,mul_comm]
  intro y hy
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hy
  obtain ⟨w,f⟩ := r i hi y m
  obtain ⟨_,_,lo,up,e⟩ := lim i hi
  have eq := branch_eq hz s i
  have inc := increase (by omega) (by omega) (Or.inl lo) eq
  exact ⟨w,e ▸ f.add (by omega) up inc eq⟩

end
end ConjectureLab.Collatz.LinearRoute
