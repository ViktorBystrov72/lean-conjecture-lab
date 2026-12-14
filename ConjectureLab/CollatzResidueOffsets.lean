module

public import ConjectureLab.CollatzResiduePotential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Backward offsets and the exact length of their binary periods
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def pull (x : ℕ) (c : ℝ) := if x%2=0 then 2*c else back c

def lost (x : ℕ) (c : ℝ) := if x%2=0 then 0 else charge c

def offset : ℕ → ℕ → ℝ
  | 0,_ => 2
  | k+1,x => pull x (offset k (shortcut x))

/-- Charge at the start of a word with k more steps after the first. -/
def fee (k x : ℕ) := lost x (offset k (shortcut x))

theorem offset_floor (k x : ℕ) : 2 ≤ offset k x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [offset,pull]
    split
    · linarith only [ih (shortcut x)]
    exact back_floor _

theorem offset_mono (x : ℕ) : Monotone fun k => offset k x := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero => exact offset_floor _ _
  | succ k ih =>
    simp only [offset,pull]
    split
    · exact mul_le_mul_of_nonneg_left (ih _) (by norm_num)
    exact back_mono (ih _)

theorem fee_nonneg (k x : ℕ) : 0 ≤ fee k x := by
  rw [fee,lost]
  split
  · exact le_rfl
  exact charge_nonneg _

theorem fee_le (k x : ℕ) : fee k x ≤ 1 := by
  rw [fee,lost]
  split
  · norm_num
  exact charge_le (offset_floor _ _)

theorem fee_anti (x : ℕ) : Antitone fun k => fee k x := by
  intro i j l
  simp only [fee,lost]
  split
  · exact le_rfl
  exact charge_anti (offset_mono _ l)

theorem lift_step (k x z : ℕ) :
    let y := 2^(k+1)*z+x
    y%2=x%2 ∧ shortcut y = 2^k*(if x%2=0 then z else 3*z)+shortcut x := by
  dsimp only
  rw [pow_succ',mul_assoc]
  have e : (2*(2^k*z)+x)%2=x%2 := by omega
  refine ⟨e,?_⟩
  unfold shortcut
  rw [e]
  split
  · omega
  rw [mul_left_comm (2^k) 3]
  omega

theorem offset_lift (k x z : ℕ) : offset k (2^k*z+x) = offset k x := by
  induction k generalizing x z with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := lift_step k x z
    rw [offset,offset,pull,pull,a,b,ih]

theorem fee_lift (k x z : ℕ) : fee k (2^(k+1)*z+x) = fee k x := by
  obtain ⟨a,b⟩ := lift_step k x z
  rw [fee,fee,lost,lost,a,b,offset_lift]

theorem offset_mod (k x : ℕ) : offset k (x%2^k) = offset k x := by
  simpa only [Nat.div_add_mod] using (offset_lift k (x%2^k) (x/2^k)).symm

theorem fee_mod (k x : ℕ) : fee k (x%2^(k+1)) = fee k x := by
  simpa only [Nat.div_add_mod] using (fee_lift k (x%2^(k+1)) (x/2^(k+1))).symm

theorem even_offset (k x : ℕ) : offset (k+1) (2*x) = 2*offset k x := by
  rw [offset,pull,(Flux.even_rule _).1,ite_eq_left (by omega)]

theorem odd_offset (k x : ℕ) : offset (k+1) (2*x+1) = back (offset k (3*x+2)) := by
  rw [offset,pull,(Flux.odd_rule _).1,ite_eq_right (by omega)]

theorem even_fee (k x : ℕ) : fee k (2*x) = 0 := by
  rw [fee,lost,ite_eq_left (by omega)]

theorem odd_fee (k x : ℕ) : fee k (2*x+1) = charge (offset k (3*x+2)) := by
  rw [fee,lost,(Flux.odd_rule _).1,ite_eq_right (by omega)]

end
end ResidueBounds
end ConjectureLab.Collatz
