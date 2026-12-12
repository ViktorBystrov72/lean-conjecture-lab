module

public import ConjectureLab.CollatzInverseSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform affine control at the faster inverse clock

Fix a sufficiently large block with odd count divisible by 210.
The padded length is then additive across block boundaries. Offsets
from earlier blocks are contracted by at least a factor of two.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

open Partners

def clock (d : ℕ) := 419*d/210

variable {x d t D : ℕ}

private theorem unit_scale (u : ¬3 ∣ x) (a : ℕ) : ¬3 ∣ 2^a*x := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with v | v
  · have := Nat.prime_three.dvd_of_dvd_pow v
    omega
  · exact u v

private theorem small_block (le : d < 2*D) (e : 210*t ≤ 419*d) {z : ℕ}
    (u : ¬3 ∣ z) (p : Path t d z x) :
    ∃ y, ¬3 ∣ y ∧ Path (clock d) d y x ∧
      2^clock d*x ≤ 3^d*y + 3^(4*D)*2^clock d := by
  have cover : t ≤ clock d := by unfold clock; omega
  let y := 2^(clock d - t)*z
  have q : Path (clock d) d y x := by
    have hp := p.pad (clock d - t)
    rwa [Nat.sub_add_cancel cover] at hp
  refine ⟨y,unit_scale u _,q,?_⟩
  have h := (shortcut_envelope (clock d) y).2
  rw [q.1,q.2] at h
  have b : 3^clock d ≤ 3^(4*D)*2^clock d :=
    (Nat.pow_le_pow_right (by decide) (show clock d ≤ 4*D by unfold clock; omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [mul_add] at h
  omega

set_option exponentiation.threshold 500 in
private theorem contract (pos : 0 < D) :
    2*3^(210*D) ≤ 2^clock (210*D) := by
  rw [show clock (210*D) = 419*D by unfold clock; omega,pow_mul,pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left (by decide : 2*3^210 ≤ 2^419) D)
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ D from pos)

/-- The threshold and error constant are simultaneous over all unit
targets, with no dependence on their number of digits. -/
theorem uniform_inverse :
    ∃ D C : ℕ, 0 < D ∧ ∀ d ≥ D, ∀ x : ℕ, ¬3 ∣ x → ∃ y, ¬3 ∣ y ∧
      Path (clock d) d y x ∧ 2^clock d*x ≤ 3^d*y + C*2^clock d := by
  obtain ⟨a,ha,h⟩ := inverse_speed
  let B := 210*a
  let E := 3^(4*B)
  have base_block (d x : ℕ) (lo : B ≤ d) (hi : d < 2*B) (u : ¬3 ∣ x) :
      ∃ y, ¬3 ∣ y ∧ Path (clock d) d y x ∧
        2^clock d*x ≤ 3^d*y + E*2^clock d := by
    obtain ⟨e,z,b,uz,_,p⟩ := h d (by unfold B at lo; omega) x u
    exact small_block hi b uz p
  have bp : 0 < B := by unfold B; omega
  refine ⟨B,2*E,bp,?_⟩
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo x u
    by_cases hi : d < 2*B
    · obtain ⟨y,uy,p,le⟩ := base_block d x lo hi u
      refine ⟨y,uy,p,?_⟩
      rw [mul_assoc 2]
      omega
    obtain ⟨z,uz,q,lz⟩ := base_block B x le_rfl (by omega) u
    obtain ⟨y,uy,p,ly⟩ := ih (d-B) (by omega) (by omega) z uz
    have time : clock (d-B)+clock B = clock d := by unfold clock B at *; omega
    have turn := p.join q
    rw [time,Nat.sub_add_cancel lo] at turn
    refine ⟨_,uy,turn,?_⟩
    have ratio : 2*3^B ≤ 2^clock B := contract ha
    have r := Nat.mul_le_mul_left (E*2^clock (d-B)) ratio
    have L := Nat.mul_le_mul_left (2^clock (d-B)) lz
    have R := Nat.mul_le_mul_left (3^B) ly
    rw [← time,pow_add,show 3^d = 3^(d-B)*3^B by rw [← pow_add,Nat.sub_add_cancel lo]]
    linarith only [L,R,r]

end
end Routing
end ConjectureLab.Collatz
