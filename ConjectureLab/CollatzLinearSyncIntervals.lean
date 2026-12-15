module

public import ConjectureLab.CollatzLinearSyncPlacement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial spacing of intervals with identical infinite observations
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

theorem next_prefix (A t H : ℕ) :
    ∃ a, 3^H*2^t ≤ a ∧ A ≤ a*3^(t+2) ∧
      a*3^(t+2)+2*2^t ≤ A+27*3^H*6^t := by
  let u := 3^(t+2)
  let w := 3^H*2^t
  have v : 2*2^t ≤ u := by
    unfold u
    rw [add_comm t,pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have g : 0 < u := by unfold u; positivity
  have e : 1 ≤ w := by unfold w; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have j : 3*w*u = 27*3^H*6^t := by
    unfold w u
    rw [pow_add,show (6:ℕ)=2*3 by decide,mul_pow]
    ring
  refine ⟨w+(A/u+1),Nat.le_add_right _ _,?_⟩
  rw [← j]
  change A ≤ (w+(A/u+1))*u ∧ (w+(A/u+1))*u+2*2^t ≤ A+3*w*u
  rw [add_mul,add_mul (A/u),one_mul,mul_assoc 3]
  have l := Nat.lt_div_mul_add (a:=A) g
  have b := Nat.div_mul_le_self A u
  have r : u ≤ w*u := Nat.le_mul_of_pos_left _ e
  omega

/-- Here D+1 is the number of starts, M the modulus, and H the
number of leading digits retained in each base. -/
theorem intervals (p : 1 ≤ n) (m : 0 < M) (l : D+M ≤ 2^n) (A H r : ℕ) :
    ∃ x, A ≤ x ∧ x+D < A+27*3^H*6^(constant*n) ∧
      x ≡ r [MOD M] ∧ Readings (constant*n) H (constant*n+2) x D := by
  obtain ⟨a,g,b,u⟩ := next_prefix A (constant*n) H
  obtain ⟨x,v,w,f⟩ := under_prefix p m l g r
  exact ⟨x,b.trans v,w.trans_le u,f⟩

end
end ConjectureLab.Collatz.LinearSync
