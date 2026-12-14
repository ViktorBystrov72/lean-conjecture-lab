module

public import ConjectureLab.CollatzTransitionCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Short leading words that force each of the eighteen transitions

Append three ternary digits to the mark at the start. For each
edge the resulting cylinder fits inside the inverse image of the
last mark under the limiting multiplier. The affine offset is
absorbed at sufficiently high starts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {i j : Slot} {z x t h a b r : ℕ}

def seed (i j : Slot) (t h : ℕ) :=
  max (27*word i) ((2^t*27*word j+3^h-1)/3^h)

structure Fits (i j : Slot) (t h z : ℕ) : Prop where
  pos : 0 < t
  small : h ≤ t
  balance : phase i+27*h=17*t+1+phase j
  start : z/27=word i
  lo : 2^t*27*word j ≤ 3^h*z
  hi : 3^h*(z+1) < 2^t*27*(word j+1)

instance (i j : Slot) (t h z : ℕ) : Decidable (Fits i j t h z) :=
  decidable_of_iff (0 < t ∧ h ≤ t ∧ phase i+27*h=17*t+1+phase j ∧ z/27=word i ∧
    2^t*27*word j ≤ 3^h*z ∧ 3^h*(z+1) < 2^t*27*(word j+1)) (by
    constructor
    · rintro ⟨p,q,l,s,r,w⟩; exact ⟨p,q,l,s,r,w⟩
    · rintro ⟨p,q,l,s,r,w⟩; exact ⟨p,q,l,s,r,w⟩)

set_option maxHeartbeats 4000000 in
theorem seed_check : ∀ f ∈ entries, ∃ i j : Slot, f.1=word i ∧ f.2.1=word j ∧
    Fits i j f.2.2.1 f.2.2.2 (seed i j f.2.2.1 f.2.2.2) := by decide +kernel

theorem Fits.first (f : Fits i j t h z) (w : x/3^a=z) : Mark x i (a+3) := by
  unfold Mark
  rw [pow_add,← Nat.div_div_eq_div_mul,w]
  exact f.start

theorem cylinder_bounds (w : x/3^a=z) :
    3^a*z ≤ x ∧ x+1 ≤ 3^a*(z+1) := by
  rw [← w]
  refine ⟨Nat.mul_div_le _ _,?_⟩
  rw [mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

theorem Fits.last (f : Fits i j t h z) (w : x/3^a=z) (size : h+t ≤ a)
    (tie : b+h=oddSteps t x+a+3) : Mark (orbit shortcut t x) j b := by
  let d := oddSteps t x
  let y := orbit shortcut t x
  obtain ⟨l,r⟩ := cylinder_bounds w
  obtain ⟨lo,hi⟩ := shortcut_envelope t x
  have big : 3^h*3^t ≤ 3^d*3^a := by
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have low : 3^(b+h)*word j ≤ 3^h*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    rw [tie,pow_add,pow_add]
    change 3^d*x ≤ 2^t*y at lo
    change 2^t*(3^d*3^a*3^3*word j) ≤ _
    nlinarith only [Nat.mul_le_mul_left (3^d*3^a) f.lo,Nat.mul_le_mul_left (3^d*3^h) l,
      Nat.mul_le_mul_left (3^h) lo]
  have high : 3^h*(y+1) ≤ 3^(b+h)*(word j+1) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    rw [tie,pow_add,pow_add]
    change 2^t*(y+1) ≤ 3^d*x+3^t at hi
    change _ ≤ 2^t*(3^d*3^a*3^3*(word j+1))
    nlinarith only [Nat.mul_le_mul_left (3^d*3^a) (Nat.succ_le_of_lt f.hi),
      Nat.mul_le_mul_left (3^d*3^h) (Nat.le_of_succ_le r),Nat.mul_le_mul_left (3^h) hi,big]
  rw [add_comm b h,pow_add,mul_assoc] at low high
  have l' := Nat.le_of_mul_le_mul_left low (by positivity)
  have r' := Nat.le_of_mul_le_mul_left high (by positivity)
  rw [mul_comm (3^b)] at l' r'
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr r'))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr l')

end
end Transitions
end ConjectureLab.Collatz
