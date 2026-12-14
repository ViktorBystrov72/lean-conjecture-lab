module

public import ConjectureLab.CollatzDelayInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Odd predecessors in bands of ratio two
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- The integer b is the binary logarithm of y/3 rounded down. -/
def Band (b y : ℕ) := 3*2^b ≤ y ∧ y < 3*2^(b+1)

theorem band_exists (p : 3 ≤ y) : ∃ b, Band b y := by
  let b := Nat.log 2 (y/3)
  have l : 2^b ≤ y/3 := Nat.pow_log_le_self _ (by omega)
  have u : y/3 < 2^(b+1) := Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨b,by omega,by omega⟩

theorem Band.raise (h : Band b y) : Band (b+2) (4*y+1) := by
  unfold Band at *
  rw [pow_add _ b 2,show b+2+1 = b+1+2 by omega,pow_add _ (b+1) 2]
  omega

theorem Band.change (yband : Band b y) (xband : Band a x)
    (e : 3*x+1 = 2^g*y) : a+1 ≤ b+g ∧ b+g ≤ a+2 := by
  obtain ⟨l,u⟩ := yband
  have v := Nat.mul_le_mul_left (2^g) l
  have w := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos g)
  rw [← e,mul_left_comm,← pow_add,add_comm g] at v w
  rw [show b+1+g = b+g+1 by omega,pow_succ] at w
  obtain ⟨p,q⟩ := xband
  rw [pow_succ] at q
  constructor
  · by_contra! h
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show b+g ≤ a by omega)
    omega
  by_contra! h
  have z := Nat.pow_le_pow_right (n := 2) (by decide) (show a+3 ≤ b+g by omega)
  rw [pow_add _ a] at z
  omega

theorem predecessor (p : 5 ≤ y) (m : ¬3 ∣ y) :
    ∃ x g : ℕ, 5 ≤ x ∧ x%2 = 1 ∧ ¬3 ∣ x ∧ g ≤ 4 ∧ 3*x+1 = 2^g*y := by
  obtain ⟨j,z,c,a,e⟩ : ∃ j z : ℕ, 0 < j ∧ j ≤ 2 ∧ 3*z+1 = 2^j*y := by
    by_cases h : y%3 = 1
    · exact ⟨2,4*y/3,by decide,by decide,by rw [show 2^2=4 by rfl]; omega⟩
    exact ⟨1,2*y/3,by decide,by decide,by rw [pow_one]; omega⟩
  have q : z%2 = 1 ∧ 3 ≤ z := by
    rcases (show j=1 ∨ j=2 by omega) with rfl|rfl <;> norm_num at e <;> omega
  by_cases h : 3 ∣ z
  · refine ⟨4*z+1,j+2,by omega,by omega,by omega,by omega,?_⟩
    rw [pow_add,mul_right_comm,← e]
    ring
  exact ⟨z,j,by omega,q.1,h,by omega,e⟩

end
end Delays
end ConjectureLab.Collatz
