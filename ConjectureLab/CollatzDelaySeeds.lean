module

public import ConjectureLab.CollatzDelayBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A sequence of delays with successive increments one or two
after subtracting the band index
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Seed (i h : ℕ) : Prop :=
  ∃ y b, 5 ≤ y ∧ y%2 = 1 ∧ ¬3 ∣ y ∧ Band b y ∧ b ≤ 3*i ∧ Clock y (b+h) (i+1)

theorem initial : Seed 0 4 :=
  ⟨5,0,by decide,by decide,by decide,⟨by decide,by decide⟩,by decide,five⟩

theorem Seed.extend (w : Seed i h) :
    ∃ v, Seed (i+1) v ∧ h+1 ≤ v ∧ v ≤ h+2 := by
  obtain ⟨y,b,p,_,m,f,l,c⟩ := w
  obtain ⟨x,g,z,o,u,s,e⟩ := predecessor p m
  obtain ⟨a,t⟩ := band_exists (show 3 ≤ x by omega)
  have bnd := f.change t e
  refine ⟨g+(b+h)-a,⟨x,a,z,o,u,t,by omega,?_⟩,by omega,by omega⟩
  rw [Nat.add_sub_of_le (show a ≤ g+(b+h) by omega)]
  exact c.prepend (by omega) o e

def seeds : (i : ℕ) → {h // Seed i h}
  | 0 => ⟨4,initial⟩
  | i+1 =>
    let w := (seeds i).property.extend
    ⟨w.choose,w.choose_spec.1⟩

def offset (i : ℕ) := (seeds i).val

theorem offset_seed (i : ℕ) : Seed i (offset i) := (seeds i).property

theorem offset_zero : offset 0 = 4 := rfl

theorem offset_step (i : ℕ) :
    offset i + 1 ≤ offset (i+1) ∧ offset (i+1) ≤ offset i + 2 :=
  (seeds i).property.extend.choose_spec.2

theorem offset_bounds (i : ℕ) : 4+i ≤ offset i ∧ offset i ≤ 4+2*i := by
  induction i with
  | zero => simp [offset_zero]
  | succ i ih => have := offset_step i; omega

end
end Delays
end ConjectureLab.Collatz
