module

public import ConjectureLab.CollatzSeparationArcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# No ternary prefixes anywhere on a sharp return

Use the strict margin to separate lower endpoints at any possible
ternary scale. Comparing upper endpoints first selects the relevant
scale. The resulting exclusion includes the closing deletions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X : ℕ → ℕ} {p u x y k l i j q d : ℕ}

theorem Sharp.excludes (s : Sharp p u) (pos : 0 < q) (short : q < p) (px : 0 < x)
    (path : Passage (fun _ => True) x q d 0 y) (bound : ratio q d * y ≤ ratio p u ^2 * x)
    (a : ℕ) : y/3^a ≠ x := by
  intro eq
  have lower : 3^a*x ≤ y := by rw [← eq]; exact Nat.mul_div_le _ _
  have upper : y+1 ≤ 3^a*(x+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  have up : 3^d ≤ 2^q*3^a := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos x)
    rw [Nat.mul_assoc]
    have b : 3^d*(x+1) ≤ 2^q*(y+1) := by simpa using path.scale_le
    exact b.trans (Nat.mul_le_mul_left _ upper)
  obtain ⟨v,low,wide⟩ := expand lower up pos
  exact not_lt_of_ge (wide.trans bound) (mul_lt_mul_of_pos_right (s.smaller short low)
    (by exact_mod_cast px))

/-- Distinct positions give disjoint ternary prefix cylinders. -/
def Free (X : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ i j, i < p → j < p → i ≠ j → ∀ a, X i / 3^a ≠ X j

theorem free_iff : Free X p ↔ ∀ i j, i < j → j < p → ∀ a,
    X j / 3^a ≠ X i ∧ X i / 3^a ≠ X j := by
  constructor
  · exact fun h i j lt hi a =>
      ⟨h j i hi (lt.trans hi) lt.ne' a,h i j (lt.trans hi) hi lt.ne a⟩
  · intro h i j li lj ne a
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (h i j lt lj a).2
    · exact (h j i gt li a).1

theorem track_pos (a : Return p u x k l y) (hi : i ≤ p) : 0 < track x k i := by
  have px : 0 < x := by have := a.odd; omega
  exact a.large (B := 1) (shortcut_positive px) i hi

theorem sharp_free (a : Return p u x k l y) (s : Sharp p u) : Free (track x k) p := by
  apply free_iff.mpr
  intro i j lo hi b
  obtain ⟨_,_,_,_,pq,lq,pt,lt,left,right,f,r⟩ := arcs a s.gap lo hi
  exact ⟨s.excludes pq lq (track_pos a (lo.trans hi).le) left f b,
    s.excludes pt lt (track_pos a hi.le) right r b⟩

theorem cycle_free (back : orbit shortcut p x = x) (r : Record p (oddSteps p x))
    (px : 0 < x) : Free (fun i => orbit shortcut i x) p :=
  free_iff.mpr (fun _ _ lo hi a => cycle_antichain back r px lo hi a)

end
end Separation
end ConjectureLab.Collatz
