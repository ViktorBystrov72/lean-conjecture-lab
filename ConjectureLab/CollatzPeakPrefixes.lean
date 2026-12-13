module

public import ConjectureLab.CollatzPeakWinners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Every initial segment wins at its own endpoint

Both the slope comparison and the rule for tied sources survive
restriction to a prefix. A single losing comparison eliminates that
source at all longer times on its orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

theorem Peak.prefix (a : Peak S y x (t+k)) :
    Peak S (orbit shortcut t x) x t := by
  have h := a.hit
  rw [shortcut_orbit_add] at h
  refine ⟨a.allowed,rfl,?_⟩
  intro z i hz e
  have b := a.upper hz (show orbit shortcut (i+k) z = y by
    rw [shortcut_orbit_add,e,h])
  rw [slope_add,slope_add t,e] at b
  exact le_of_mul_le_mul_right b (slope_pos _ _)

theorem Winner.prefix (a : Winner S y x (t+k)) :
    Winner S (orbit shortcut t x) x t := by
  refine ⟨a.toPeak.prefix,?_⟩
  intro z i hz e l
  have h := a.hit
  rw [shortcut_orbit_add] at h
  exact a.least hz (show orbit shortcut (i+k) z = y by
    rw [shortcut_orbit_add,e,h]) (by rw [slope_add,slope_add t,e,l])

theorem Winner.root (a : Winner S y x t) : Winner S x x 0 := by
  have b : Winner S y x (0+t) := by simpa using a
  exact b.prefix

theorem Peak.extend (a : Peak S x z i) (b : Peak S y w j)
    (h : orbit shortcut k x = y) : slope i z * slope k x ≤ slope j w := by
  simpa only [slope_add,a.hit] using b.upper a.allowed
    (show orbit shortcut (i+k) z = y by rw [shortcut_orbit_add,a.hit,h])

theorem Peak.extend_eq (a : Peak S x z i) (b : Peak S y w j)
    (h : orbit shortcut k x = y) (e : slope i z * slope k x = slope j w) :
    Peak S y z (i+k) := by
  refine ⟨a.allowed,by rw [shortcut_orbit_add,a.hit,h],?_⟩
  intro v t hv l
  rw [slope_add,a.hit,e]
  exact b.upper hv l

theorem Winner.keep (a : Winner S x z i) (b : Winner S y w j)
    (h : orbit shortcut k x = y) (e : slope i z * slope k x = slope j w) :
    w ≤ z ∧ j = i+k := by
  have c := a.extend_eq b.toPeak h e
  exact ⟨b.least c.allowed c.hit (c.equal b.toPeak),(b.labels c).1⟩

end
end Peaks
end ConjectureLab.Collatz
