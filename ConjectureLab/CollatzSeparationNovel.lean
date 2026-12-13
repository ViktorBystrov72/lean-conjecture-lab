module

public import ConjectureLab.CollatzSeparationFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A local test for separation

At a record crossing, any earlier threshold reached at that same
input gives a proper prefix relation at the earlier binary length.
This is the converse to the short-lap construction.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u x k l y q v t r z : ℕ}

theorem prior_down (h : Down p u x) (rec : Record p u) (lt : q < p) (lo : 3^v < 2^q)
    (hit : Over q v x) : Down q v x :=
  ⟨hit,lt_of_not_ge (fun bad => not_lt_of_ge (rec.nested lt lo bad) h.next)⟩

theorem prior (h : Last p u x) (rec : Record p u) (lt : q < p) (lo : 3^v < 2^q)
    (hit : Over q v x) : Last q v x :=
  ⟨hit,fun i hi o => h.after i hi (rec.nested lt lo o)⟩

theorem earlier_head (b : Return q v x t r z) (le : t ≤ k) :
    ∃ d, track x k q / 3^d = x := by
  obtain ⟨d,e,_⟩ := erase (track_steps x k) t r
  rw [b.length,track_first _ _ le,b.segment.1,b.head] at e
  exact ⟨d,e.symm⟩

theorem earlier_true (a : Return p u x k l y) (b : Return q v x t r z) (lt : v < u) : t < k := by
  by_contra! le
  have e := oddSteps_add k (t-k) x
  rw [Nat.add_sub_of_le le,a.segment.2,b.segment.2] at e
  omega

theorem fresh_of_free (rec : Record p u) (a : Return p u x k l y)
    (f : Free (track x k) p) : Fresh p x := by
  intro q lt v lo hit
  obtain ⟨t,r,z,b⟩ := (prior_down a.down rec lt lo hit).returns
  obtain ⟨d,eq⟩ := earlier_head b (earlier_true a b (rec.shorter lt lo)).le
  have pos := Nat.zero_lt_of_lt (binary_longer lo)
  apply f q 0 lt (pos.trans lt) pos.ne' d
  rw [eq,track_first _ _ (Nat.zero_le _)]
  rfl

theorem fresh_iff (rec : Record p u) (a : Return p u x k l y) :
    Fresh p x ↔ Free (track x k) p :=
  ⟨fresh_free rec a,fresh_of_free rec a⟩

theorem sharp_initial (h : Last p u x) (s : Sharp p u) : Initial p x := by
  obtain ⟨_,_,_,a⟩ := h.returns
  exact (initial_iff h s.toRecord).mpr (fresh_of_free s.toRecord a (sharp_free a s))

theorem independence (h : Last p u x) (s : Sharp p u)
    (lt : q < p) (lo : 3^v < 2^q) (i : ℕ) : ¬ Over q v (orbit shortcut i x) :=
  sharp_initial h s i q lt v lo

end
end Separation
end ConjectureLab.Collatz
