module

public import ConjectureLab.CollatzCutScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An integer potential for all paths in a region

Sum the scales of the upper endpoint over a reference circuit
on the boundary. Each binary move pays the period for a rise and
subtracts the weight of the circuit. A ternary deletion subtracts
the period. The estimates hold at every vertex of the region.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {X : ℕ → ℕ} {p x y i j : ℕ}

def offset (X : ℕ → ℕ) (p : ℕ) := (range p).sup X

def potential (X : ℕ → ℕ) (p x : ℕ) := ∑ i ∈ range p, scale (offset X p) (X i) x

theorem below_offset (hi : i < p) : X i + 1 ≤ 3^offset X p := by
  have b : X i ≤ offset X p := le_sup (f := X) (mem_range.mpr hi)
  exact (b.trans_lt Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _)

theorem Circuit.below_next (c : Circuit X p) (hi : i < p) :
    X (i+1) + 1 ≤ 3^offset X p := by
  rcases lt_or_eq_of_le (show i+1 ≤ p from hi) with lt | eq
  · exact below_offset lt
  · rw [eq, c.loop]
    exact below_offset c.long

theorem potential_mono (X : ℕ → ℕ) (p : ℕ) (le : x ≤ y) :
    potential X p x ≤ potential X p y :=
  sum_le_sum fun _ _ => scale_mono _ _ le

theorem potential_add (X : ℕ → ℕ) (p : ℕ) (eq : x+1 = 3^j*(y+1)) :
    potential X p x = potential X p y + p*j := by
  unfold potential
  have e := sum_congr (s₁ := range p) rfl fun i hi =>
    scale_exact (below_offset (X := X) (mem_range.mp hi)) eq
  simpa [sum_add_distrib] using e

theorem potential_strict (hi : i < p) (eq : x+1 = 3^j*(X i+1)) (lt : x < y) :
    potential X p x < potential X p y := by
  apply sum_lt_sum (fun _ _ => scale_mono _ _ lt.le)
  exact ⟨i, mem_range.mpr hi, scale_gap (below_offset hi) eq lt⟩

theorem Rim.binary_step (c : Rim A X p) (h : Region A) (xy : Allowed x y) (ay : A y) :
    potential X p y + weight X p ≤ potential X p x + p*rise x y := by
  let H := offset X p
  have one (i : ℕ) (hi : i ∈ range p) :
      scale H (X (i+1)) y + rise (X i) (X (i+1)) ≤ scale H (X i) x + rise x y :=
    (scale_add_le (c.below_next (mem_range.mp hi))).mpr
      (compare_step h ay (c.inside (i+1)) xy (c.edge i) (scale_spec H (X i) x))
  have bound := sum_le_sum one
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range] at bound
  have cyc := c.sum_next (fun z => scale H z y)
  rw [cyc] at bound
  simpa [potential, weight, H] using bound

theorem Rim.ternary_step (c : Rim A X p) (h : Region A) (ax : A (x/3)) :
    potential X p (x/3) + p ≤ potential X p x := by
  let H := offset X p
  have one (i : ℕ) (hi : i ∈ range p) :
      scale H (X i) (x/3) + 1 ≤ scale H (X i) x :=
    (scale_add_le (below_offset (X := X) (mem_range.mp hi))).mpr
      (compare_drop h ax (c.inside i) (scale_spec H (X i) x))
  have bound := sum_le_sum one
  simpa [sum_add_distrib, potential, H] using bound

end
end Cuts
end ConjectureLab.Collatz
