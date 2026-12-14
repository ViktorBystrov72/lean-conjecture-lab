module

public import ConjectureLab.CollatzCountDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A logarithmic synchronization time with a prescribed low block

For x and y below 2^(r+1), a common translation by a multiple of
2^r makes their endpoints and odd counts agree within 11r+6 steps.
All higher binary digits remain free.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {r s a b x y z t i j d : ℕ}

theorem lift_meet (z : ℕ) :
    Meet t (2^t*z+x) (2^t*z+y) ↔ Meet t x y := by
  unfold Meet
  simp only [orbit_shortcut_affine,oddSteps_affine]
  constructor
  · rintro ⟨p,q⟩
    rw [q] at p
    exact ⟨Nat.add_left_cancel p,q⟩
  · rintro ⟨p,q⟩
    rw [p,q]
    exact ⟨rfl,rfl⟩

theorem lift_later (p : Meet t x y) (l : t ≤ s) (z : ℕ) :
    Meet s (2^s*z+x) (2^s*z+y) := by
  apply (lift_meet _).mpr
  simpa only [Nat.add_sub_of_le l] using p.advance (s-t)

theorem Fuse.original
    (p : Fuse (oddSteps r x) (oddSteps r y) (orbit shortcut r x)
      (orbit shortcut r y) s) :
    ∃ z < 2^s, Meet (r+s) (2^r*z+x) (2^r*z+y) := by
  obtain ⟨z,t,l,e,f⟩ := p
  have m : Meet (r+t) (2^r*z+x) (2^r*z+y) := by
    unfold Meet
    simp only [shortcut_orbit_add,oddSteps_add,orbit_shortcut_affine,oddSteps_affine]
    exact ⟨e,f⟩
  have n := m.advance (s-t)
  rw [add_assoc,Nat.add_sub_of_le l] at n
  have cut (x : ℕ) : 2^r*z+x=2^(r+s)*(z/2^s)+(2^r*(z%2^s)+x) := by
    rw [pow_add,mul_assoc,← add_assoc,← mul_add,Nat.div_add_mod]
  rw [cut x,cut y,lift_meet] at n
  exact ⟨_,Nat.mod_lt _ (Nat.two_pow_pos _),n⟩

private theorem ordered (l : a ≤ b) (hi : b ≤ r)
    (f : x < 3^a*2) (g : y < 3^b*2) : Fuse a b x y (10*r+6) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  have p := Nat.pow_le_pow_right (by decide : 0 < 3) hi
  have h : 3^j*x < 3^(a+j)*2 := by
    rw [add_comm,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left f (by positivity)
  have c : Close j x y (2*3^r) := by unfold Close; omega
  have d : 2*3^j ≤ 2*3^r :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have lt : 2*3^r < 2^(2*r+2) := by
    rw [pow_add,pow_mul]
    have := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) r
    have := Nat.two_pow_pos (2*r)
    rw [pow_mul] at this
    omega
  exact (fuse a c d lt).later (by have := cost_le j; omega)

theorem bounded (l : a ≤ r) (h : b ≤ r)
    (f : x < 3^a*2) (g : y < 3^b*2) : Fuse a b x y (10*r+6) := by
  rcases le_total a b with q | q
  · exact ordered q h f g
  · exact (ordered q l g f).symm

/-- Both prescribed low blocks may be arbitrary. The common
shift parameter can be taken strictly below 2^(10r+6). -/
theorem pair (h : x < 2^r*2) (k : y < 2^r*2) :
    ∃ z < 2^(10*r+6), Meet (11*r+6) (2^r*z+x) (2^r*z+y) := by
  rw [show 11*r+6=r+(10*r+6) by omega]
  exact (bounded (oddSteps_le r x) (oddSteps_le r y)
    (shortcut_block_lt h) (shortcut_block_lt k)).original


/-- Every pair of fixed low bits has a subcylinder of counted
fusion. Both of its higher tails are still arbitrary and equal. -/
theorem pair_class (h : x < 2^r*2) (k : y < 2^r*2) :
    ∃ z < 2^(10*r+6), ∀ m, Meet (11*r+6)
      (2^(11*r+6)*m+(2^r*z+x)) (2^(11*r+6)*m+(2^r*z+y)) := by
  obtain ⟨z,l,f⟩ := pair h k
  exact ⟨_,l,fun m => (lift_meet m).mpr f⟩

end
end Fusion
end ConjectureLab.Collatz
