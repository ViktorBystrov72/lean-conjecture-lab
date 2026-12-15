module

public import ConjectureLab.CollatzDualStride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A test using just two binary lengths at distance three
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

def triple (x a : ℕ) : Prop := position x (a+3) = position x a+6

theorem triple_mark (p : 0 < x) (b : triple x a) :
    position x (a+2) = position x a+4 ∧
    (orbit shortcut (position x a+1) x = 2 ∨ orbit shortcut (position x a+1) x = 8) := by
  let t := position x a
  unfold triple at b
  have h : position x (a+2) = t+4 := by
    have g := stride p (a+2)
    rw [show a+2+1=a+3 by omega] at g
    have := spread p a 2
    unfold t
    omega
  refine ⟨h,(LeadTrit.test_iff (shortcut_positive p _)).mp ⟨?_,?_⟩⟩
  · have g := next_one p (show position x a=t by rfl)
    have c := stride p (a+1)
    rw [show a+1+1=a+2 by omega] at c
    change bit (orbit shortcut (t+1) x) = 1
    have := stride p a
    unfold t at *
    omega
  change bit (orbit shortcut 4 (orbit shortcut (t+1) x)) = 1
  rw [← shortcut_orbit_add,show t+1+4=t+4+1 by omega]
  have g := next_one p h
  rw [show a+2+1=a+3 by omega] at g
  unfold t at *
  omega

theorem triple_power (p : 0 < x) (b : triple x a) :
    orbit grow (a+2) x = 2^(position x a+4) := by
  obtain ⟨h,l⟩ := triple_mark p b
  have z : orbit shortcut (position x a+4) x = 1 := by
    rw [show position x a+4=position x a+1+3 by omega,shortcut_orbit_add]
    rcases l with e|e <;> rw [e] <;> rfl
  have c := enough p (a+2)
  rw [h,z,Nat.log_one_right,add_zero] at c
  rw [← c,restore,z,mul_one]

theorem power_triple (p : 0 < x) (e : orbit grow (a+2) x = 2^t) :
    triple x a ∧ t = position x a+4 := by
  have l := (Nat.mul_le_mul_left (3^2) (binary p (a:=a) rfl).1).trans
    (grow_lower (orbit grow a x) 2)
  rw [← grow_add,e] at l
  have u : position x (a+2) = t := by rw [position,e,Nat.log_pow (by decide)]
  have c : position x a+3 < t := by
    apply (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
    rw [pow_add]
    rw [mul_comm]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : 2^3 < (3:ℕ)^2) (by positivity)).trans_le l
  have v := (spread p a 2).2
  have r : t = position x a+4 := by omega
  refine ⟨?_,r⟩
  unfold triple
  rw [position,show a+3=a+2+1 by omega,grow_add,e,grow_powers,Nat.log_pow (by decide)]
  omega

end
end ConjectureLab.Collatz.BinaryReadings
