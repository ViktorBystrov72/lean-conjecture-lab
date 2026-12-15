module

public import ConjectureLab.CollatzLinearRoutePoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The last doubling bounds the total mass uniformly
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {A : Rates} {ρ β γ : ℝ} {F : ℕ → ℝ}

theorem Shares.finish (s : Shares A ρ β γ) (p : 128 ≤ m) (l : b ≤ m)
    (h : Major b m (1-ρ) F) :
    (∑ x ∈ active b (2*m), fourier.evolve A (2*m) m F x) ≤ 1 := by
  obtain ⟨G,hg,c⟩ := h
  calc
    _ ≤ ∑ x ∈ active b (2*m),
        (ρ*short m x + β*long m G x + γ*fourier.transfer m G x) := by
      apply sum_le_sum
      intro x hx
      unfold short long Kernel.transfer Kernel.evolve
      rw [mul_expect,mul_expect,mul_expect,← expect_add_distrib,← expect_add_distrib]
      apply expect_le_expect
      intro w hw
      have a := ancestor_slice l hx hw
      exact s.bound (used m x w) (hits (2*m) x w) (fourier.bounds _ _ _).1 (hg.1 _ a) (c _ a)
    _ ≤ ρ+β+γ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (sum_combined (short_mass p l) (long_mass p l hg) s.left s.middle)
        (mul_le_of_le_one_right s.right (hg.forward l fourier).2)
    _ = _ := s.sum

theorem Shares.profile {j : ℕ} (s : Shares A (A.factor^j)⁻¹ β γ)
    (p : 128 ≤ b) (i : ℕ) :
    (∑ x ∈ active b (2^(i+1+j)*b), fourier.profile A b (2^(i+1+j)*b) x) ≤ A.r^i := by
  induction i with
  | zero =>
    rw [pow_zero,zero_add,add_comm 1,pow_succ' (2:ℕ),mul_assoc,
      Kernel.profile_step _ _ (scale_ge b j)]
    exact s.finish (p.trans (scale_ge _ _)) (scale_ge _ _) (fourier.profile_major A p j)
  | succ i ih =>
    rw [show i.succ+1+j = (i+1+j)+1 by omega,pow_succ' (2:ℕ),mul_assoc,
      Kernel.profile_step _ _ (scale_ge b _),pow_succ' A.r]
    exact (fourier.contract A (p.trans (scale_ge _ _)) (scale_ge _ _)
      (fun _ => fourier.profile_low A (scale_ge _ _))).trans
        (mul_le_mul_of_nonneg_left ih A.pos.le)

end
end ConjectureLab.Collatz.LinearRoute
