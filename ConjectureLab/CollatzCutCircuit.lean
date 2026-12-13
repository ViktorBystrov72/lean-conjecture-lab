module

public import ConjectureLab.CollatzCutBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Circuits chosen on the boundary

A circuit counts rises among binary moves. The clock excludes the
endpoint. The boundary rule selects a circuit of least positive
return time, without any ternary deletion.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {X : ℕ → ℕ} {p x y : ℕ}

/-- The optional deletion has weight zero even at an odd input. -/
def rise (x y : ℕ) : ℕ := if y = x/2 then 0 else 1

def weight (X : ℕ → ℕ) (t : ℕ) : ℕ := ∑ i ∈ range t, rise (X i) (X (i+1))

theorem weight_next (X : ℕ → ℕ) (t : ℕ) :
    weight X (t+1) = weight X t + rise (X t) (X (t+1)) := sum_range_succ _ _

theorem rise_bounds (h : Allowed x y) :
    2*y < 3^rise x y * (x+1) ∧ 3^rise x y * (x+1) ≤ 2*(y+1) := by
  unfold rise
  split
  · simp only [pow_zero, one_mul]
    omega
  · rcases h with e | ⟨_, e⟩
    · contradiction
    · rw [pow_one]
      omega

structure Circuit (X : ℕ → ℕ) (p : ℕ) : Prop where
  long : 0 < p
  edge : ∀ i, Allowed (X i) (X (i+1))
  period : ∀ i, X (i+p) = X i

structure Rim (A : ℕ → Prop) (X : ℕ → ℕ) (p : ℕ) : Prop extends Circuit X p where
  inside : ∀ i, Leaf A (X i)
  rule : ∀ i, X (i+1) = choose A (X i)
  least : ∀ q, 0 < q → q < p → X q ≠ X 0

theorem Circuit.loop (h : Circuit X p) : X p = X 0 := by simpa using h.period 0

theorem Rim.alive (c : Rim A X p) (i : ℕ) : A (X i) := (c.inside i).1

theorem Rim.lower (c : Rim A X p) (h : Region A) (i : ℕ) :
    rise (X i) (X (i+1)) = 1 ↔ ¬ A (X i / 2) := by
  rw [c.rule, ← (c.inside i).forced h]
  simp [rise]

theorem Region.circuit (h : Region A) : ∃ X p, Rim A X p := by
  classical
  obtain ⟨z, hz⟩ := h.leaf_exists
  obtain ⟨B, bound⟩ := h.finite_cut
  let f := choose A
  let v (i : ℕ) := f^[i] z
  have ok (i : ℕ) : Leaf A (v i) := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [show v (i+1) = choose A (v i) from Function.iterate_succ_apply' _ _ _]
      exact (ih.move h).2
  have sub : Set.MapsTo v (range (B+1)) (range B) :=
    fun i _ => mem_range.mpr (bound _ (ok i))
  obtain ⟨i, j, lt, eq⟩ : ∃ i j, i < j ∧ v i = v j := by
    obtain ⟨i, _, j, _, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp : (range B).card < (range (B+1)).card) sub
    rcases lt_or_gt_of_ne ne with l | g
    · exact ⟨i, j, l, eq⟩
    · exact ⟨j, i, g, eq.symm⟩
  let Y (t : ℕ) := v (i+t)
  have go (t : ℕ) : Y (t+1) = choose A (Y t) := by
    unfold Y v
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
  have ex : ∃ q, 0 < q ∧ Y q = Y 0 :=
    ⟨j-i, by omega, by unfold Y; rw [Nat.add_sub_of_le lt.le, Nat.add_zero, eq]⟩
  let q := Nat.find ex
  obtain ⟨pos, ret⟩ := Nat.find_spec ex
  refine ⟨Y, q, ⟨⟨pos, ?_, ?_⟩, fun t => ok (i+t), go, ?_⟩⟩
  · intro t
    rw [go]
    exact ((ok (i+t)).move h).1
  · intro t
    induction t with
    | zero => simpa [q] using ret
    | succ t ih => rw [Nat.succ_add, go (t+q), ih, go t]
  · exact fun t pt lt e => Nat.find_min ex lt ⟨pt, e⟩

theorem Circuit.sum_next (c : Circuit X p) (f : ℕ → ℕ) :
    ∑ i ∈ range p, f (X (i+1)) = ∑ i ∈ range p, f (X i) := by
  have eq := sum_range_succ' (fun i => f (X i)) p
  rw [sum_range_succ, c.loop] at eq
  exact (Nat.add_right_cancel eq).symm

end
end Cuts
end ConjectureLab.Collatz
