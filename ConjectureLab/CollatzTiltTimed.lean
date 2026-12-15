module

public import ConjectureLab.CollatzTiltLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a bound on one sequence of reductions to a synchronized residue class
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

open Fusion (Run)

variable {D J U : ℕ}

theorem timed (p : 0 < n) (u : b ≤ n) (l : r < 2^b) (v : D+1 ≤ 2^n)
    (h : 2580000*n ≤ W) (j : 2^500 ≤ J) (o : J ≤ U) (w : U^10 ≤ W) (c : W ≤ U^k)
    (a : 300*reach J W k + duration J U (reach J W k) < 2^(J-2))
    (e : 200*n + k * duration J U (reach J W k) ≤ H) :
    ∃ y < 2^H, y%2^b = r ∧ Run H y D := by
  obtain ⟨x,f,q,g,d⟩ := initial_set p u l v h
  obtain ⟨t,m,z,i,s⟩ := iterate j o w a g (starts_nonempty _ _ _)
    (d.trans (Nat.le_self_pow (by decide) _)) (d.trans c)
  have B : 200*n+t ≤ H := (Nat.add_le_add_left m _).trans e
  have Z : 2^(200*n)*z+x ≡ x [MOD 2^b] :=
    (show 2^(200*n)*z+x ≡ x [MOD 2^(200*n)] from Nat.ModEq.modulus_mul_add).of_dvd
      (pow_dvd_pow 2 (by omega))
  exact ⟨_,(append_lt i f).trans_le (Nat.pow_le_pow_right (by decide) B),Eq.trans Z q,
    (one_image s).next B⟩

end
end ConjectureLab.Collatz.Tilt
