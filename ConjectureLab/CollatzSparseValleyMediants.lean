module

public import ConjectureLab.CollatzSparseValleyFarey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constructing the Farey pair by integer comparisons

The two fractions begin at 0/1 and 1/1. Moving one endpoint
to their mediant preserves the unit determinant and increases
the sum of denominators. No real input is part of the algorithm.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section
namespace Farey

variable {F : Farey} {P n : ℕ}

def initial : Farey := ⟨1,0,1,1⟩

def next (F : Farey) : Farey :=
  if 3^(F.a+F.b) < 2^(F.q+F.r) then ⟨F.q+F.r,F.a+F.b,F.r,F.b⟩
  else ⟨F.q,F.a,F.q+F.r,F.a+F.b⟩

theorem initial_valid : initial.Valid := by
  constructor <;> norm_num [initial]

theorem Valid.next_valid (e : F.Valid) : F.next.Valid := by
  have d := e.det
  have l := Markers.binary_longer e.left
  have u := e.small
  have p := e.pos
  unfold next
  split
  next lo =>
    refine ⟨lo,e.right,?_,e.pos,e.small⟩
    dsimp
    linarith only [d]
  next hi =>
    have g := (lt_or_gt_of_ne (Markers.powers_ne
      (by omega : 0 < F.q+F.r) (F.a+F.b))).resolve_left hi
    refine ⟨e.left,g,?_,by dsimp; omega,by dsimp; omega⟩
    dsimp
    linarith only [d]

theorem Valid.progress (e : F.Valid) :
    F.q+F.r < F.next.q+F.next.r ∧ F.next.q ≤ F.q+F.r ∧ F.next.r ≤ F.q+F.r := by
  have a := e.qpos
  have b := e.pos
  unfold next
  split <;> dsimp <;> omega

def climb (P : ℕ) : ℕ → Farey → Farey
  | 0, F => F
  | n+1, F => if P ≤ F.q+F.r then F else climb P n F.next

def forLength (P : ℕ) := climb P P initial

structure Covers (F : Farey) (P : ℕ) : Prop extends F.Valid where
  span : P ≤ F.q+F.r
  leftShort : F.q < P
  rightShort : F.r < P

theorem climb_covers (e : F.Valid) (room : P ≤ F.q+F.r+n)
    (l : F.q < P) (r : F.r < P) : (climb P n F).Covers P := by
  induction n generalizing F with
  | zero =>
    exact ⟨e,by simpa [climb] using room,l,r⟩
  | succ n ih =>
    rw [climb]
    split
    next done => exact ⟨e,done,l,r⟩
    next todo =>
      obtain ⟨a,b,c⟩ := e.progress
      exact ih e.next_valid (by omega) (by omega) (by omega)

theorem covers (h : 1 < P) : (forLength P).Covers P :=
  climb_covers initial_valid (Nat.le_add_left _ _) h h

end Farey
end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
