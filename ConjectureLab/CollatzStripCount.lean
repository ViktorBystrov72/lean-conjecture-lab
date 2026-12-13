module

public import ConjectureLab.CollatzStripTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A linear bound for every incoming tree

Each positive valuation level gives at most two codes per admissible
exponent. The rise-rate bound then puts the total below three times
the binary length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem pair_card (a v : ℕ) : (pair a v).card = 2 := by simp [pair]

theorem pool_card (z p d : ℕ) : 2*(pool z p d).card ≤ 4*p + 5*d := by
  let cells := fun v => (row z d v).biUnion (fun i => pair i v)
  have r (v : ℕ) : (cells v).card ≤ 2*(row z d v).card := by
    apply card_biUnion_le.trans
    simp [pair_card,mul_comm]
  have all : ((range p).biUnion cells).card ≤ 2 * ∑ v ∈ range p, (row z d v).card := by
    apply card_biUnion_le.trans
    rw [mul_sum]
    exact sum_le_sum (fun v _ => r v)
  have init : ((range d).image (fun i => Code.mk i 0 0)).card ≤ d :=
    card_image_le.trans (card_range d).le
  have m := card_union_le ((range d).image (fun i => Code.mk i 0 0))
    ((range p).biUnion cells)
  change (pool z p d).card ≤ _ at m
  have := rows_bound z p d
  omega

theorem Strip.tree_limit (g : Strip p u z) : 27*(tree p u z).card ≤ 79*p := by
  have m : (tree p u z).card ≤ (pool z p (p-u)).card :=
    card_image_le.trans (card_filter_le _ _)
  have a := pool_card z p (p-u)
  have b := g.rate
  have e := g.less
  omega

theorem Strip.linear (g : Strip p u z) : (tree p u z).card < 3*p := by
  have := g.tree_limit
  have := g.time
  omega

theorem Strip.forest (h : Strip p u x) :
    ∃! z, Sink p u z ∧ x ∈ tree p u z := by
  obtain ⟨t,z,v,g⟩ := h.terminal
  refine ⟨z,⟨g,(tree_iff g.member).mpr ⟨t,v⟩⟩,?_⟩
  rintro y ⟨a,b⟩
  obtain ⟨i,r⟩ := (tree_iff a.member).mp b
  exact (r.unique a v g).2

theorem Trail.clock (h : Trail p u x t z) : t < 2*p-u := by
  obtain ⟨c,g,_,rfl⟩ := h.encode
  obtain ⟨a,b⟩ := g.limits h.last
  unfold Code.count at b
  unfold Code.time
  omega

end
end PrefixForest
end ConjectureLab.Collatz
