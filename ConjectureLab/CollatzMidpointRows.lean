module

public import ConjectureLab.CollatzHarmonicMaximum
public import ConjectureLab.CollatzMarkerOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common endpoint with three evenly spaced label pairs

A displacement has a time coordinate and an odd-count coordinate.
A row uses the number of odd inputs on the shortest of the three
paths as its index. Its two outer starts can be chosen independently.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

def Row (n d t u : ℕ) : Prop :=
  (∃ a, orbit grow (u+d) n = 2^t*orbit grow d a) ∧
  (∃ b, orbit grow (u+(u+d)) b = 2^t*orbit grow (u+d) n)

/-- An extension by u odd inputs at a time cost t, up to synchronization. -/
def Back (n t u : ℕ) : Prop := ∃ b, Same (orbit grow u b) (2^t*n)

def Match (n t u : ℕ) : Prop := Saves (orbit grow u n) t ∧ Back n t u

theorem Row.later (f : Row n d t u) (le : d ≤ e) : Row n e t u := by
  obtain ⟨⟨a,h⟩,⟨b,g⟩⟩ := f
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
  · rw [← add_assoc,grow_add _ j,h,grow_scale,← grow_add]
  rw [← add_assoc u d,← add_assoc,grow_add _ j,g,grow_scale,← grow_add]

theorem Row.matching (f : Row n d t u) : Match n t u := by
  obtain ⟨⟨a,h⟩,⟨b,g⟩⟩ := f
  exact ⟨saves_iff.mpr ⟨a,d,by rw [← grow_add,grow_scale,h]⟩,
    b,u+d,by rw [← grow_add,grow_scale,g]⟩

theorem Match.eventually (f : Match n t u) : ∀ᶠ d in atTop, Row n d t u := by
  obtain ⟨a,l⟩ := saves_iff.mp f.1
  obtain ⟨b,h⟩ := f.2
  obtain ⟨i,r⟩ := InverseMass.persistent l
  obtain ⟨j,s⟩ := InverseMass.persistent h
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop j] with d ei ej
  have A := r d ei
  have B := s (u+d) (by omega)
  rw [← grow_add,grow_scale] at A B
  exact ⟨⟨a,A⟩,b,B⟩

theorem match_iff : Match n t u ↔ ∃ d, Row n d t u :=
  ⟨fun h => h.eventually.exists,fun ⟨_,h⟩ => h.matching⟩

theorem origin (n : ℕ) : Match n 0 0 := by
  exact ⟨saves_zero _,n,by simp only [orbit,pow_zero,one_mul]; exact Same.refl _⟩

end
end Midpoints
end ConjectureLab.Collatz
