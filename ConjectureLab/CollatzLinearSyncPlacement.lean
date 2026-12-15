module

public import ConjectureLab.CollatzLinearSyncDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locating a synchronized block under a prescribed ternary prefix
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

open Fusion (Run)
open Census (offset offset_spec)

/-- One offset aligns a complete synchronized block with a ternary prefix.
A second offset selects an arbitrary starting class inside the block. -/
theorem locate (f : Run t y (D+(M-1))) (p : 0 < M) (l : D+M ≤ 2^t)
    (g : 3^H*2^t ≤ a) (r : ℕ) :
    ∃ x, a*3^(t+2) ≤ x ∧ x+D < a*3^(t+2)+2*2^t ∧
      x ≡ r [MOD M] ∧ Readings t H (t+2) x D := by
  let A := a*3^(t+2)
  let z := A+offset (2^t) y A
  obtain ⟨u,e⟩ := offset_spec (Nat.two_pow_pos t) y A
  obtain ⟨v,h⟩ := offset_spec p r z
  let b := offset M r z
  have q : A ≤ z ∧ z < A+2^t := by unfold z; omega
  have w : Run t z (D+(M-1)) := f.congr e
  have c : Run t (z+b) D := by
    intro i m
    have j := w b (by unfold b; omega)
    have k := w (b+i) (by unfold b; omega)
    rw [add_assoc z b i]
    exact ⟨j.1.symm.trans k.1,j.2.symm.trans k.2⟩
  have o : z+b+D < A+2*2^t := by unfold b; omega
  refine ⟨z+b,q.1.trans (Nat.le_add_right _ _),o,h,readings c ?_ g ?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ t+2)
  intro i hi
  have j : 2*2^t ≤ 3^(t+2) := by
    rw [add_comm t,pow_add]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  apply Nat.div_eq_of_lt_le
  · change A ≤ _
    omega
  rw [add_mul,one_mul]
  change _ < A+_
  omega

theorem under_prefix (p : 1 ≤ n) (m : 0 < M) (l : D+M ≤ 2^n)
    (g : 3^H*2^(constant*n) ≤ a) (r : ℕ) :
    ∃ x, a*3^(constant*n+2) ≤ x ∧ x+D < a*3^(constant*n+2)+2*2^(constant*n) ∧
      x ≡ r [MOD M] ∧ Readings (constant*n) H (constant*n+2) x D := by
  obtain ⟨y,_,_,f⟩ := all_sizes p (Nat.zero_le _) (by decide : 0 < 2^0)
    (show D+(M-1)+1 ≤ 2^n by omega)
  exact locate (f y (Nat.ModEq.refl _)) m (l.trans
    (Nat.pow_le_pow_right (by decide) (seed p).1)) g r

end
end ConjectureLab.Collatz.LinearSync
