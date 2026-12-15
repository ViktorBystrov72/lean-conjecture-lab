module

public import ConjectureLab.CollatzMismatchDigit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The position of the first disagreement determines a unique suffix length
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem Break.suffix (h : Break t x) (a : 0 < k) (b : k ≤ t) :
    log 3 ≤ drift k (orbit shortcut (t-k) x) ↔ residue k ≤ residue t := by
  have z := h.before (t-k) (by omega)
  have l := drift_add (t-k) k x
  rw [Nat.sub_add_cancel b,h.drift_eq] at l
  have u := (Palindrome.residue_bounds h.pos).2
  constructor
  · intro g
    have e := Palindrome.rank_add_one g (by linarith only [z.1,l,u])
    have d : drift k (orbit shortcut (t-k) x) = log 3 + residue k := by
      rw [Palindrome.by_ones,Palindrome.residue,e,LogTwoThree.diff,LogTwoThree.diff,
        Nat.cast_add,Nat.cast_one]
      ring
    linarith only [d,z.1,l]
  intro w
  by_contra! g
  have e : rank k = ones k (orbit shortcut (t-k) x) := by
    rw [Palindrome.rank_iff,← Palindrome.by_ones]
    exact ⟨by linarith only [l,z.2,(Palindrome.residue_bounds h.pos).1],g⟩
  rw [Palindrome.by_ones k,← e] at l
  change log 3 + residue t = _ + residue k at l
  linarith only [w,l,z.2]

/-- Stop at the first positive index with a residue at most the terminal residue. -/
structure Pick (t k : ℕ) : Prop where
  pos : 0 < k
  length : k ≤ t
  low : residue k ≤ residue t
  earlier : ∀ j, 0 < j → j < k → residue t < residue j

theorem pick (l : 0 < t) : ∃ k, Pick t k := by
  classical
  have v : ∃ k : ℕ, 0 < k ∧ residue k ≤ residue t := ⟨t,l,le_rfl⟩
  have g := Nat.find_spec v
  exact ⟨_,g.1,Nat.find_min' v ⟨l,le_rfl⟩,g.2,fun i h e =>
    lt_of_not_ge fun f => Nat.find_min v e ⟨h,f⟩⟩

theorem Pick.unique (a : Pick t k) (b : Pick t i) : k=i :=
  le_antisymm (le_of_not_gt fun w => b.low.not_gt (a.earlier i b.pos w))
    (le_of_not_gt fun w => a.low.not_gt (b.earlier k a.pos w))

theorem Pick.record (a : Pick t k) : Palindrome.Record k :=
  ⟨a.pos,fun i b l => a.low.trans_lt (a.earlier i b l)⟩

end
end ConjectureLab.Collatz.Mismatch
