module

public import ConjectureLab.CollatzCutPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reading the positions of boundary circuits

At the right endpoints of the reference cells, the order of the
potential agrees strictly with the order of the scaled integers.
Reducing the potential modulo the period therefore gives distinct
phases. In particular the least period and rise count are coprime.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {X Y : ℕ → ℕ} {p q i j a b : ℕ}

theorem potential_order {x : ℕ} (hj : j < p) :
    3^a * (x+1) ≤ 3^b * (X j+1) ↔
      potential X p x + p*a ≤ potential X p (X j) + p*b := by
  obtain ⟨u, cx⟩ : ∃ u, u+1 = 3^a * (x+1) :=
    ⟨3^a * (x+1)-1, Nat.sub_add_cancel (show 0 < 3^a * (x+1) by positivity)⟩
  obtain ⟨y, cy⟩ : ∃ y, y+1 = 3^b * (X j+1) :=
    ⟨3^b * (X j+1)-1, Nat.sub_add_cancel (show 0 < 3^b * (X j+1) by positivity)⟩
  rw [← potential_add X p cx, ← potential_add X p cy, ← cx, ← cy, Nat.add_le_add_iff_right]
  exact ⟨potential_mono X p, fun e => le_of_not_gt fun gt =>
    not_lt_of_ge e (potential_strict hj cy gt)⟩

theorem Rim.compare (c : Rim A X p) (h : Region A) (short : q < p) (b : ℕ) :
    3^weight X q * (X 0 + 1) ≤ 3^b * (X q + 1) ↔ q*weight X p ≤ p*b := by
  rw [potential_order short]
  have e := c.exact h short.le
  omega

theorem Rim.no_tie (c : Rim A X p) (h : Region A) (pos : 0 < q) (short : q < p)
    (b : ℕ) : q*weight X p ≠ p*b := by
  intro e
  have le := (c.compare h short b).mpr e.le
  have ge : 3^b * (X q + 1) ≤ 3^weight X q * (X 0 + 1) := by
    rw [potential_order c.long]
    have := c.exact h short.le
    omega
  exact c.least _ pos short ((c.inside q).separated (c.inside 0) h (le_antisymm ge le)).2

theorem Rim.coprime (c : Rim A X p) (h : Region A) : Nat.Coprime p (weight X p) := by
  let d := Nat.gcd p (weight X p)
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ c.long
  obtain ⟨r, hp⟩ := Nat.gcd_dvd_left p (weight X p)
  obtain ⟨s, hu⟩ := Nat.gcd_dvd_right p (weight X p)
  change p = d*r at hp
  change weight X p = d*s at hu
  change d = 1
  by_contra! ne
  have rp : 0 < r := Nat.pos_of_mul_pos_left (hp ▸ c.long : 0 < d*r)
  have lt : r < p := by
    rw [hp]
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) rp
  apply c.no_tie h rp lt s
  rw [hu, hp]
  ring

theorem Rim.same_period (c : Rim A X p) (h : Region A) (cy : Rim A Y q) :
    p = q ∧ weight X p = weight Y q := by
  have eq := c.unique_rate h cy
  have a : p ∣ q := (c.coprime h).dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _)
  have b : q ∣ p := (cy.coprime h).dvd_of_dvd_mul_right (by rw [←eq]; exact dvd_mul_right _ _)
  have e := Nat.dvd_antisymm a b
  subst q
  exact ⟨rfl, Nat.mul_left_cancel c.long eq⟩

end
end Cuts
end ConjectureLab.Collatz
