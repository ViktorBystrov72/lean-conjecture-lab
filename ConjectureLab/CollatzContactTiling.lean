module

public import ConjectureLab.CollatzContactGuard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A canonical representative for each ternary target residue
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem best_exists (B y : ℕ) :
    ∃ x t j, Path t j x y ∧ j ≤ B ∧ Best B y x t j := by
  obtain ⟨x,t,j,p,b,r⟩ := cheapest_exists B (y+3^B)
  have w := r.best p b (Nat.le_add_left _ _)
  have m : y+3^B ≡ y [MOD 3^B] := Nat.add_mod_right _ _
  obtain ⟨v,q,e⟩ := Frontier.transplant p (m.of_dvd (Nat.pow_dvd_pow 3 b))
  exact ⟨v,t,j,q,b,w.move m.symm e⟩

theorem best_unique (p : Path t j x y) (b : j ≤ B) (w : Best B y x t j)
    (q : Path s i z y) (a : i ≤ B) (v : Best B y z s i) :
    t=s ∧ j=i ∧ x=z := by
  have e := le_antisymm (v.maximal p b) (w.maximal q a)
  exact ⟨(Midpoints.gain_eq e).1,(Midpoints.gain_eq e).2,
    le_antisymm (w.tie q a e.symm) (v.tie p b e)⟩

theorem Best.short (w : Best B y x t j) (a : j ≤ B) : t ≤ 2*B := by
  have e := time_bound (j := 0) (h := B) (by simpa using a) (w.maximal (at_start y)
    (Nat.zero_le B))
  simpa using e

theorem tile_range (p : Path t j x y) (a : j ≤ B) :
    x < index B t j ↔ y < 3^B := by
  constructor
  · intro l
    have q := shortcut_block_lt (s := t) (m := x) (v := 3^(B-j)) l
    rwa [p.1,p.2,← pow_add,Nat.add_sub_of_le a] at q
  intro l
  apply Nat.lt_of_mul_lt_mul_right (a := 3^j)
  rw [index_eq a,mul_comm x]
  have e := (shortcut_envelope t x).1
  rw [p.1,p.2] at e
  exact e.trans_lt (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _))

def Tile (B t j x : ℕ) : Prop :=
  x < index B t j ∧ oddSteps t x = j ∧ Pass t (B-j) x

theorem tile_iff (l : j ≤ B) :
    Tile B t j x ↔ ∃ y < 3^B, Path t j x y ∧ Best B y x t j := by
  constructor
  · rintro ⟨v,e,w⟩
    have p : Path t j x (orbit shortcut t x) := ⟨rfl,e⟩
    unfold Pass at w
    rw [e,Nat.add_sub_of_le l] at w
    exact ⟨_,(tile_range p l).mp v,p,w⟩
  rintro ⟨y,b,p,w⟩
  refine ⟨(tile_range p l).mpr b,p.2,?_⟩
  unfold Pass
  rwa [p.1,p.2,Nat.add_sub_of_le l]

end
end Contacts
end ConjectureLab.Collatz
