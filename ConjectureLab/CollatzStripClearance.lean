module

public import ConjectureLab.CollatzStripLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Clearance from a near power of two

The first restored increment at the point after an exit gives a
lower bound on the relative gap. Applying the height estimate to
the path to that exit excludes every bounded input at late records.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem Sink.clearance (h : Sink p u z) :
    2*3^u ≤ (9*z+3)*(2^p-3^u) := by
  have inc := first_increment (shortcut_positive h.member.pos 1) h.member.rises
  change (3*shortcut z+1)*3^u ≤ 3 * orbit grow u (shortcut z) at inc
  have e := odd_double h.odd
  rw [Nat.mul_sub]
  have g := h.member.gap
  have le := Nat.mul_le_mul_left (9*z+3) g.le
  apply Nat.le_sub_of_add_le
  nlinarith only [h.exit,inc,congrArg (fun n => n*2^p) e,congrArg (fun n => n*3^u) e]

theorem Strip.clearance (h : Strip p u x) :
    2*3^u < 9*(x+1)^2*(2^p-3^u) := by
  obtain ⟨t,z,g,s⟩ := h.terminal
  exact s.clearance.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by have := g.crest; omega) (Nat.sub_pos_of_lt h.gap))

theorem Strip.far (h : Strip p u x) : ¬Near (2*(x+1)^2) p u := by
  intro n
  have c := h.clearance
  have e := Nat.sub_add_cancel h.gap.le
  nlinarith only [c,n.2,congrArg (fun r => (x+1)^2*r) e,Nat.zero_le (3^u)]

theorem absent (small : x ≤ z) (near : Near (2*(z+1)^2) p u) : ¬Strip p u x :=
  fun g => g.far (near.smaller (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

theorem late_records (z : ℕ) :
    ∃ Q, ∀ p u, Q < p → Record p u → ∀ x ≤ z, ¬Strip p u x := by
  obtain ⟨q,v,g⟩ := near_exists (2*(z+1)^2)
  exact ⟨q,fun _ _ l r _ sm => absent sm (r.later l g)⟩

end
end PrefixForest
end ConjectureLab.Collatz
