module

public import ConjectureLab.CollatzDualCarry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small positive binary remainder delays any first arrival
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

theorem rem_time (p : 0 < z) (l : z < 2^b) (t : ℕ) :
    t < 2*oddSteps t z+b := by
  have q := Minima.four_bound p (oddSteps t z)
  rw [restore] at q
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,pow_mul]
  exact ((Nat.le_mul_of_pos_right (2^t) (shortcut_positive p t)).trans q).trans_lt
    (Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < 4^oddSteps t z))

theorem rem_depth (c : Clock x s k) (e : orbit grow d x = 2^t+z)
    (a : 0 < z) (l : z < 2^t) :
    d < k ∧ t < s ∧ d+oddSteps t z ≤ k := by
  have r : position x d = t := by
    rw [position,e]
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  have u : d < k := by
    by_contra! h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [c.later] at e
    rw [position,c.later,Nat.log_pow (by decide)] at r
    rw [r] at e
    omega
  have v := ordered c.pos u
  rw [r,position,c.hit,Nat.log_pow (by decide)] at v
  have w := enough c.pos d
  rw [r,(remainder c.pos r e).2.2] at w
  exact ⟨u,v,w.symm.trans_le ((oddSteps_mono v.le x).trans_eq c.path.2)⟩

theorem rem_ordinary (c : Clock x s k) (e : orbit grow d x = 2^t+z)
    (a : 0 < z) (l : z < 2^t) (q : z < 2^b) :
    2*d+t < 2*k+b ∧ 4*(t+d)+5*t < 4*(s+k)+5*b := by
  obtain ⟨u,_,h⟩ := rem_depth c e a l
  have w := rem_time a q t
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u.le
  have v := grow_lower (orbit grow d x) j
  rw [← grow_add,c.hit,e] at v
  have y : 2^j*2^j*2^j*2^(2*t) ≤ 2^(2*s) := by
    rw [← pow_add,← pow_add,show j+j+j=3*j by omega,pow_mul 2 3,
      mul_comm 2 t,mul_comm 2 s,pow_mul 2 t,pow_mul 2 s]
    have r := Nat.pow_le_pow_left (by decide : 2^3 ≤ (3:ℕ)^2) j
    rw [← pow_mul 3,mul_comm 2 j,pow_mul 3] at r
    have h : 3^j*2^t ≤ 2^s := (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans v
    exact (Nat.mul_le_mul_right _ r).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left h 2)
  rw [← pow_add,← pow_add,← pow_add] at y
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp y
  omega

end
end ConjectureLab.Collatz.BinaryReadings
