module

public import ConjectureLab.CollatzSeparationInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All prefix obstructions point back to the input

A prefix relation on a record lap must produce a proper directed
return to the initial vertex. When the relation crosses through the
closing deletions, follow the remaining steps and cancel their rises.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u x k l y i j : ℕ}

def Initial (p x : ℕ) : Prop := ∀ i, Fresh p (orbit shortcut i x)

theorem initial_iff (h : Last p u x) (r : Record p u) : Initial p x ↔ Fresh p x := by
  constructor
  · exact fun f => f 0
  · intro f i
    rcases Nat.eq_zero_or_pos i with rfl|pos
    · exact f
    intro q lt v lo o
    exact not_lt_of_ge o (h.excludes r lt lo i pos)

theorem track_tail (x : ℕ) (ge : k ≤ i) (le : i ≤ j) :
    track x k j = track x k i / 2^(j-i) := by
  unfold track
  rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.div_div_eq_div_mul,← pow_add,
    show i-k+(j-i)=j-k by omega]

def Clean (p x k : ℕ) : Prop :=
  ∀ q, 0 < q → q < p → ∀ a, track x k q / 3^a ≠ x

theorem forward_free (f : Clean p x k) (h : Return p u x k l y) (r : Record p u)
    (lo : i < j) (hi : j < p) (a : ℕ) : track x k j / 3^a ≠ track x k i := by
  rcases Nat.eq_zero_or_pos i with rfl|pi
  · rw [track_first _ _ (Nat.zero_le _)]
    exact f _ lo hi a
  rcases le_or_gt i k with le|gt
  · exact interior h r pi le lo hi.le a
  · rw [track_tail x gt.le lo.le]
    have s := Nat.div_lt_self (track_pos h (lo.trans hi).le)
      (Nat.one_lt_two_pow (show j-i ≠ 0 by omega))
    exact ((Nat.div_le_self _ _).trans_lt s).ne

theorem backward_free (f : Clean p x k) (h : Return p u x k l y) (r : Record p u)
    (lo : i < j) (hi : j < p) (a : ℕ) : track x k i / 3^a ≠ track x k j := by
  rcases le_or_gt j k with le|gt
  · rcases Nat.eq_zero_or_pos i with rfl|pi
    · rw [← h.lap.loop]
      exact interior h r lo le hi le_rfl a
    · rw [track_first _ _ (lo.le.trans le),track_first _ _ le]
      exact (h.antichain r pi lo le a).2
  · intro eq
    have endpt := track_tail x gt.le hi.le
    rw [h.lap.loop,track_first _ _ (Nat.zero_le _)] at endpt
    obtain ⟨d,e,_⟩ := erase (track_steps x k) i (p-j)
    rw [← eq,Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.div_div_eq_div_mul,e,
      Nat.div_div_eq_div_mul,← pow_add] at endpt
    exact f (i+(p-j)) (by omega) (by omega) _ endpt.symm

theorem clean_iff (r : Record p u) (h : Return p u x k l y) :
    Clean p x k ↔ Free (track x k) p := by
  constructor
  · intro f
    exact free_iff.mpr (fun _ _ lo hi b =>
      ⟨forward_free f h r lo hi b,backward_free f h r lo hi b⟩)
  · intro f q pos lt a
    have e := f q 0 lt (pos.trans lt) pos.ne' a
    rw [track_first _ _ (Nat.zero_le _)] at e
    exact e

theorem fresh_free (r : Record p u) (h : Return p u x k l y)
    (f : Fresh p x) : Free (track x k) p := by
  apply (clean_iff r h).mp
  intro q pos lt a
  simpa only [pow_zero,one_mul] using f.track (show 0 < x by have := h.odd; omega) k 0 a
    (i := q) (by omega) (by omega)

end
end Separation
end ConjectureLab.Collatz
