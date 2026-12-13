module

public import ConjectureLab.CollatzSmoothPrefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite ternary boundaries for the optional deletion graph

Take a nonempty collection of positive starts closed under taking
children in both prefix trees. Suppose each member has a successor in
the collection, using a shortcut or a deletion in base two or three.
Its minimal ternary prefixes form a finite set. On this set, take the
binary deletion whenever it stays in the collection, and rise otherwise.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {x y z j : ℕ}

/-- A set with no terminal point under the three moves. -/
structure Region (A : ℕ → Prop) : Prop where
  inhabited : ∃ x, A x
  positive : ∀ {x}, A x → 0 < x
  binary : ∀ {x}, A (x/2) → A x
  ternary : ∀ {x}, A (x/3) → A x
  next : ∀ {x}, A x → A (x/2) ∨ A (x/3) ∨ (x%2 = 1 ∧ A ((3*x+1)/2))

def Leaf (A : ℕ → Prop) (x : ℕ) : Prop := A x ∧ ¬ A (x/3)

theorem Region.extend_two (h : Region A) (j : ℕ) (a : A (x/2^j)) : A x := by
  induction j generalizing x with
  | zero => simpa using a
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at a
    exact h.binary (ih a)

theorem Region.extend_three (h : Region A) (j : ℕ) (a : A (x/3^j)) : A x := by
  induction j generalizing x with
  | zero => simpa using a
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at a
    exact h.ternary (ih a)

/-- A single member gives an eventual threshold by smooth truncation. -/
theorem Region.cofinite (h : Region A) : ∃ B, ∀ x ≥ B, A x := by
  obtain ⟨z, az⟩ := h.inhabited
  obtain ⟨B, hb⟩ := smooth_prefix z (h.positive az)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨i, j, e⟩ := hb x hx
  rw [← Nat.div_div_eq_div_mul] at e
  exact h.extend_two i (h.extend_three j (e.symm ▸ az))

theorem Region.leaf_exists (h : Region A) : ∃ x, Leaf A x := by
  classical
  let z := Nat.find h.inhabited
  have a : A z := Nat.find_spec h.inhabited
  exact ⟨z, a, Nat.find_min h.inhabited (Nat.div_lt_self (h.positive a) (by decide))⟩

theorem Region.finite_cut (h : Region A) : ∃ B, ∀ x, Leaf A x → x < B := by
  obtain ⟨B, hb⟩ := h.cofinite
  refine ⟨3*B, fun x hx => ?_⟩
  by_contra! big
  exact hx.2 (hb _ (by omega))

theorem Leaf.excludes (hx : Leaf A x) (h : Region A) (pos : 0 < j) : ¬A (x/3^j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  exact fun e => hx.2 (h.extend_three k e)

open scoped Classical in
def choose (A : ℕ → Prop) (x : ℕ) : ℕ :=
  if A (x/2) then x/2 else (3*x+1)/2

theorem Leaf.move (hx : Leaf A x) (h : Region A) :
    Allowed x (choose A x) ∧ Leaf A (choose A x) := by
  unfold choose
  split
  · rename_i yes
    refine ⟨.inl rfl, yes, fun bad => hx.2 (h.binary ?_)⟩
    rwa [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  · rename_i no
    obtain ⟨odd, rise⟩ := ((h.next hx.1).resolve_left no).resolve_left hx.2
    exact ⟨.inr ⟨odd, rfl⟩, rise, by rwa [show (3*x+1)/2/3 = x/2 by omega]⟩

theorem choose_of_half (half : A (x/2)) :
    choose A x = x/2 := by
  unfold choose
  split <;> tauto

/-- Delete the binary digit if this remains possible on the boundary. -/
theorem Leaf.forced (hx : Leaf A x) (h : Region A) :
    choose A x ≠ x/2 ↔ ¬ A (x/2) := by
  constructor
  · exact fun ne a => ne (choose_of_half a)
  · exact fun no e => no (e ▸ (hx.move h).2.1)

end
end Cuts
end ConjectureLab.Collatz
