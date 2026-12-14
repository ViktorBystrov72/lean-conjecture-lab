module

public import ConjectureLab.CollatzReturnLocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One return with the true affine correction

The extra multiplier is the normalized height divided by the
initial integer. No assumption on the parity pattern within a
return is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

variable {x y a b c d t h s : ℕ}

theorem lift_identity (p : 0 < x) (m : (c,d,t,h) ∈ entries) (eq : s+a=b+h) :
    radix^carry c d*(factor d*((y:ℚ)/3^b)) =
      stride*(factor c*((x:ℚ)/3^a))*(2^t*y/3^s/x) := by
  have f : radix^carry c d*factor d*(3^h/2^t) = stride*factor c := (rows _ m).2
  have xp : (x:ℚ) ≠ 0 := by positivity
  rw [← mul_assoc stride,← f]
  field_simp
  have q : (3:ℚ)^s*3^a = 3^b*3^h := by rw [← pow_add,← pow_add,eq]
  linear_combination (y * factor d * radix^carry c d) * q

def gain (t x : ℕ) := height t x / x

theorem gain_one (p : 0 < x) (t : ℕ) : 1 ≤ gain t x := by
  rw [gain,le_div_iff₀ (by positivity),one_mul]
  exact le_height _ _

theorem gain_pos (p : 0 < x) (t : ℕ) : 0 < gain t x := zero_lt_one.trans_le (gain_one p t)

theorem gain_add (p : 0 < x) (i j : ℕ) :
    gain (i+j) x = gain i x * gain j (orbit shortcut i x) := by
  have pos : 0 < (orbit shortcut i x : ℝ) := by exact_mod_cast shortcut_positive p i
  unfold gain
  rw [height_add]
  unfold height
  field_simp

theorem Marked.lift (m : Marked x) :
    (radix:ℝ)^bitAt x*(location (nextVisit x):ℝ) =
      (stride:ℝ)*(location x:ℝ)*gain (jumpTime x) x := by
  obtain ⟨i,j,a,b,g⟩ := m.segment
  have start : x/3^a=word i := g.first
  have finish : nextVisit x/3^b=word j := g.last
  have im : word i ∈ words := List.get_mem words i
  have jm : word j ∈ words := List.get_mem words j
  have tie := (g.difference (by decide)).1
  rw [path_weight] at tie
  have f := lift_identity (y := nextVisit x) (a := a) (b := b) m.pos
    (show (word i,word j,jumpTime x,shift i j (jumpTime x)) ∈ entries from g.true_graph) tie
  rw [bitAt,symbol_eq im start,symbol_eq jm finish,at_head jm finish,at_head im start,gain,height]
  have q := congrArg (Rat.cast : ℚ → ℝ) f
  push_cast at q ⊢
  exact q


end
end ReturnRotation
end ConjectureLab.Collatz
