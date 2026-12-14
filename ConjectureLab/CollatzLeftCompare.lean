module

public import ConjectureLab.CollatzLeftSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The change in scale between opposite endpoints

Measure the right endpoint x+1 against the left endpoint z.
In one step the adjusted scale can stay fixed or increase by one.
This estimate uses no height restriction on the tested path.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def rankAt (H x z : ℕ) := scale H (z-1) x

theorem rank_le (pz : 0 < z) : rankAt H x z ≤ j ↔ 3^H*(x+1) ≤ 3^j*z := by
  rw [rankAt,scale_le,Nat.sub_add_cancel pz]

theorem rank_add_le (pz : 0 < z) (big : z ≤ 3^H) :
    rankAt H x z + i ≤ j ↔ 3^(H+i)*(x+1) ≤ 3^j*z := by
  rw [rankAt,scale_add_le (show z-1+1 ≤ 3^H by omega),Nat.sub_add_cancel pz]

theorem compare_back (xy : Allowed x y) (g : Lower A z b w)
    (e : 3^(H+b)*(y+1) ≤ 3^j*w) :
    3^(H+rise x y)*(x+1) ≤ 3^j*z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^b by positivity)
  calc
    _ = 3^(H+b)*(3^rise x y*(x+1)) := by rw [pow_add,pow_add]; ring
    _ ≤ 3^(H+b)*(2*(y+1)) := Nat.mul_le_mul_left _ (rise_bounds xy).2
    _ = 2*(3^(H+b)*(y+1)) := by ring
    _ ≤ 2*(3^j*w) := Nat.mul_le_mul_left _ e
    _ = 3^j*(2*w) := by ring
    _ ≤ 3^j*(3^b*z) := Nat.mul_le_mul_left _ g.bounds.1
    _ = _ := by ring

theorem compare_ahead (g : Lower A z b w)
    (e : 3^(H+rise x y)*(x+1) ≤ 3^j*z) :
    3^(H+b)*(3^rise x y*(x+1)) ≤ 3^j*(2*w+z%2) := by
  rw [← g.rounding]
  calc
    _ = 3^b*(3^(H+rise x y)*(x+1)) := by rw [pow_add,pow_add]; ring
    _ ≤ 3^b*(3^j*z) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

theorem change_bounds (h : Region A) (xy : Allowed x y) (g : Lower A z b w)
    (big : z ≤ 3^H) (large : w ≤ 3^H) :
    rankAt H x z + rise x y ≤ rankAt H y w + b ∧
    rankAt H y w + b ≤ rankAt H x z + rise x y + 1 := by
  have pz := h.positive g.src.1
  have pw := h.positive g.dst.1
  constructor
  · rw [rank_add_le pz big]
    exact compare_back xy g ((rank_add_le pw large).mp le_rfl)
  · rw [rank_add_le pw large,pow_succ,mul_assoc]
    calc
      _ ≤ 3^(H+b)*(3^rise x y*(x+1)) := Nat.mul_le_mul_left _
        (by have := (rise_bounds xy).1; omega)
      _ ≤ 3^(rankAt H x z+rise x y)*(2*w+z%2) :=
        compare_ahead g ((rank_add_le pz big).mp le_rfl)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end
end CutPairs
end ConjectureLab.Collatz
