module

public import ConjectureLab.CollatzCutTour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exact minimizing period for floors from 3 through 47

The contraction of the possible rates to a single reduced fraction
also determines both counts of every minimizing boundary circuit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {m p : ℕ} {X : ℕ → ℕ}

def sample := ([ 47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233, 350, 175,
    263, 395, 593, 890, 445, 668, 334, 167, 251, 377, 188, 94 ] : List ℕ)

def around (i : ℕ) : ℕ := sample[i%27]?.getD 0

theorem sample_period (i : ℕ) : around (i+27) = around i := by
  simp [around]

theorem sample_steps (i : ℕ) : 47 ≤ around i ∧ Allowed (around i) (around (i+1)) := by
  have h : ∀ j : Fin 27, 47 ≤ around j.val ∧
      (around (j.val+1) = around j.val / 2 ∨
        (around j.val % 2 = 1 ∧ around (j.val+1) = (3*around j.val+1)/2)) := by
    decide +kernel
  have a : around (i%27) = around i := by simp [around]
  have b : around (i%27+1) = around (i+1) := by simp [around, Nat.mod_add_mod]
  have c := h ⟨i%27,Nat.mod_lt _ (by decide)⟩
  change 47 ≤ around (i%27) ∧ Allowed (around (i%27)) (around (i%27+1)) at c
  rwa [a,b] at c

theorem sample_circuit : Circuit around 27 :=
  ⟨by decide,fun i => (sample_steps i).2,sample_period⟩

theorem sample_weight : weight around 27 = 17 := by
  have path := along (A := fun i => 3 ≤ i)
    (fun i => le_trans (by decide : 3 ≤ 47) (sample_steps i).1) sample_circuit.edge 27
  rw [sample_circuit.loop] at path
  have a := (gap_iff path (by decide)).2.mp (by decide +kernel)
  omega

theorem sample_live (hi : m ≤ 47) : ∃ x, Live m x :=
  ⟨_,sample_circuit.live (fun i => hi.trans (sample_steps i).1) 0⟩

theorem plateau (c : Rim (Live m) X p) (lo : 3 ≤ m) (hi : m ≤ 47) :
    p = 27 ∧ weight X p = 17 := by
  have a := c.minimum (c.region (by omega)) sample_circuit
    (sample_circuit.live (fun i => hi.trans (sample_steps i).1))
  rw [sample_weight] at a
  have path := c.attains.change (B := fun i => 3 ≤ i) (fun _ h => lo.trans h.floor)
  have eq := (gap_iff path c.long).2.mp ((gap_iff path c.long).1.mpr (by omega))
  have dv : p ∣ 27 :=
    (c.coprime (c.region (by omega))).dvd_of_dvd_mul_right
      (by rw [← eq]; simp)
  have b := Nat.le_of_dvd (by decide) dv
  have := c.long
  omega

theorem plateau_exists (lo : 3 ≤ m) (hi : m ≤ 47) :
    ∃ X, Rim (Live m) X 27 ∧ weight X 27 = 17 := by
  obtain ⟨X,p,c⟩ := (live_region (by omega : 0 < m) (sample_live hi)).circuit
  obtain ⟨rfl,e⟩ := plateau c lo hi
  exact ⟨X,c,e⟩

theorem higher_floors (c : Rim (Live m) X p) (lo : 48 ≤ m) :
    63*p < 100*weight X p := by
  simpa using above_gap (c.attains.change (fun _ h => h.extend lo)) c.long


end
end Cuts
end ConjectureLab.Collatz
