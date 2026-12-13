module

public import ConjectureLab.CollatzMixedFull
public import ConjectureLab.CollatzDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Least starts at a prescribed odd count

A leader has no even partner at this depth and is the least
start with its restored image. Both tests persist towards shallower
depths. Passing all the tests singles out one start per primitive
class.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

structure Leader (d x : ℕ) : Prop where
  pos : 0 < x
  fast : ¬Can d 1 x
  least : ∀ z, orbit grow d z = orbit grow d x → x ≤ z

structure Head (x : ℕ) : Prop where
  prim : Primitive x
  least : ∀ z, Same z x → x ≤ z

theorem Leader.earlier (a : Leader d x) (l : i ≤ d) : Leader i x := by
  refine ⟨a.pos,fun h => a.fast (h.later l),?_⟩
  intro z e
  apply a.least
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [grow_add,grow_add i j x,e]

theorem Leader.odd (a : Leader d x) : ¬2 ∣ x := by
  rintro ⟨z,rfl⟩
  apply a.fast
  exact ⟨z,by simpa using grow_scale d 1 z⟩

theorem Leader.unique (a : Leader d x) (b : Leader d z)
    (e : orbit grow d x = orbit grow d z) : x = z :=
  (a.least z e.symm).antisymm (b.least x e)

theorem Head.leader (a : Head x) (d : ℕ) : Leader d x :=
  ⟨a.prim.pos,fun h => a.prim ⟨d,h⟩,fun z e => a.least z ⟨d,e⟩⟩

theorem head_iff : Head x ↔ ∀ d, Leader d x := by
  refine ⟨Head.leader,fun a => ⟨?_,?_⟩⟩
  · rintro ⟨d,h⟩
    exact (a d).fast h
  · rintro z ⟨d,e⟩
    exact (a d).least z e

theorem Head.unique (a : Head x) (b : Head z) (e : Same x z) : x = z :=
  (a.least z e.symm).antisymm (b.least x e)

theorem head_exists (p : Primitive x) : ∃ z, Head z ∧ Same z x := by
  classical
  have h : ∃ z, Same z x := ⟨x,Same.refl _⟩
  have e : Same (Nat.find h) x := Nat.find_spec h
  exact ⟨_,⟨fun a => p ((same_saves e).mp a),fun _ b => Nat.find_min' h (b.trans e)⟩,e⟩

theorem head_weight (px : 0 < x) (inj : InjectiveOrbit x) :
    ∃ z, Head z ∧ survival x ≤ survival z := by
  obtain ⟨k,w,c⟩ := core_exists px inj 0
  obtain ⟨z,a,e⟩ := head_exists c.prim
  refine ⟨z,a,?_⟩
  rw [e.weight a.prim.pos,c.weight px,pow_zero,div_one]
  exact le_mul_of_one_le_left (survival_bounds x).1 (one_le_pow₀ (by norm_num))

end
end OddMass
end ConjectureLab.Collatz
