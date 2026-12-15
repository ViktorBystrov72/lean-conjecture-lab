module

public import ConjectureLab.CollatzSyncHorizon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At a prescribed odd count and with an arbitrary block of low binary digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (Run)
variable {D : ℕ}

theorem add_odd (l : t ≤ d) (x : ℕ) :
    ∃ z, oddSteps (t+d) (2^t*z+x) = d := by
  let a := oddSteps t x
  have b : a ≤ d := (oddSteps_le _ _).trans l
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le b
  have w : oddSteps d (2^a*(2^k-1)) = k := by
    rw [e,oddSteps_add,(halves _ _).1,(halves _ _).2,Positions.all_odd,zero_add]
  obtain ⟨z,h⟩ := Fusion.select a (orbit shortcut t x) d (2^a*(2^k-1))
  refine ⟨z,?_⟩
  rw [oddSteps_add,oddSteps_affine,orbit_shortcut_affine,counts_mod h,w]
  exact e.symm

theorem fixed_count (g : Run t x D) (l : t ≤ d) :
    ∃ y < 2^(t+d), y ≡ x [MOD 2^t] ∧ Run (t+d) y D ∧ oddSteps (t+d) y = d := by
  obtain ⟨z,h⟩ := add_odd l x
  let y := (2^t*z+x)%2^(t+d)
  have m : y ≡ 2^t*z+x [MOD 2^(t+d)] := Nat.mod_modEq _ _
  have a : y ≡ x [MOD 2^t] :=
    (m.of_dvd (pow_dvd_pow 2 (Nat.le_add_right t d))).trans Nat.ModEq.modulus_mul_add
  exact ⟨y,Nat.mod_lt _ (Nat.two_pow_pos _),a,(g.congr a).next (Nat.le_add_right _ _),
    (counts_mod m).trans h⟩

theorem capacity (l : r < 2^b) (p : 0 < n) (u : 2*b ≤ n)
    (w : 2^b*(D+1) ≤ 2^n) (z : deadline n ≤ d) :
    ∃ y < 2^(deadline n+d), y%2^b=r ∧
      ∀ x, x ≡ y [MOD 2^(deadline n+d)] →
        Run (deadline n+d) x D ∧ oddSteps (deadline n+d) x = d := by
  obtain ⟨x,_,a,g⟩ := short_run l p u w
  obtain ⟨y,h,e,v,c⟩ := fixed_count g z
  have b' : b ≤ deadline n := le_trans (by omega : b ≤ n) (time_ge _)
  refine ⟨y,h,?_,fun m f => ⟨v.congr f,(counts_mod f).trans c⟩⟩
  exact Eq.trans (e.of_dvd (pow_dvd_pow 2 b')) a

end
end ConjectureLab.Collatz.Synchronization
