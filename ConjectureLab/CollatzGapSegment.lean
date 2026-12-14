module

public import ConjectureLab.CollatzGapContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factoring a common stretch of even inputs off the end of a segment
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Positions

variable {A d i s r x y X Y W Z U V t : ℕ}

theorem even_tail (h : oddSteps i x = oddSteps (i+r) x) :
    level d i x = 2^r*level d (i+r) x := by
  have b : oddSteps r (orbit shortcut i x) = 0 := by
    rw [oddSteps_add] at h
    omega
  have e := restore r (orbit shortcut i x)
  rw [b,← shortcut_orbit_add] at e
  change orbit shortcut i x = _ at e
  rw [level,level,← h,e,mul_left_comm]

theorem segment (c : oddSteps (i+s) x ≤ d)
    (b : oddSteps (i+s) x ≤ oddSteps i x + A)
    (h : oddSteps (i+s) x = oddSteps (i+s+r) x) :
    ∃ k u w, k ≤ A ∧ k+u ≤ d ∧ Pattern s k w ∧
      level d i x + 3^u*w = 2^(s+r)*level d (i+s+r) x := by
  let k := oddSteps s (orbit shortcut i x)
  let u := d-oddSteps (i+s) x
  have l : oddSteps (i+s) x = oddSteps i x + k := oddSteps_add _ _ _
  have f : u+k = d-oddSteps i x := by unfold u; omega
  obtain ⟨w,p,e⟩ := of_path (show Path s k (orbit shortcut i x) (orbit shortcut (i+s) x)
    from ⟨(shortcut_orbit_add _ _ _).symm,rfl⟩)
  refine ⟨k,u,w,by omega,by omega,p,?_⟩
  calc
    _ = 3^u*(3^k*orbit shortcut i x+w) := by
      rw [level,mul_add,← mul_assoc,← pow_add,f]
    _ = 2^s*level d (i+s) x := by rw [e,mul_left_comm]; rfl
    _ = _ := by rw [even_tail h,pow_add,mul_assoc]

theorem sub_identity (a : X+W=2^t*U) (b : Y+Z=2^t*V) (l : Y ≤ X) :
    (↑(X-Y:ℕ):ℚ)+↑W-↑Z = 2^t*((U:ℚ)-V) := by
  have r : (X:ℚ)+W = 2^t*U := by exact_mod_cast a
  have q : (Y:ℚ)+Z = 2^t*V := by exact_mod_cast b
  rw [Nat.cast_sub l]
  linarith only [r,q]

theorem multiple (a : X+W=2^t*U) (b : Y+Z=2^t*V) (l : Y ≤ X) :
    High t ((↑(X-Y:ℕ):ℚ)+↑W-↑Z) := by
  refine ⟨(U:ℤ)-V,?_⟩
  push_cast
  exact sub_identity a b l

theorem equal_end (a : X+W=2^t*U) (b : Y+Z=2^t*V) (l : Y ≤ X)
    (z : (↑(X-Y:ℕ):ℚ)+↑W-↑Z = 0) : U=V := by
  rw [sub_identity a b l] at z
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by positivity))

end
end ConjectureLab.Collatz.SparseGap
