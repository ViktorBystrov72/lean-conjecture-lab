module

public import ConjectureLab.CollatzLinearRouteSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A forward exponential moment on the frequency tree
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
theorem lower_rest (s : Slice b m r t k) (l : j ≤ k) :
    Slice b m (r-j) t (k-j) := by
  have := s.depth
  refine ⟨s.large,by omega,s.top,?_⟩
  intro p
  have := s.space (by omega)
  omega

variable {F : ℕ → ℝ}

theorem forward_base (s : Slice b m 0 t k) (a : n+k=t)
    (q : ∀ x ∈ active b n, 0 ≤ F x) :
    (𝔼 w ∈ flips k, ∑ y ∈ active b t, pay 0 t F w y) ≤ ∑ x ∈ active b n, F x := by
  have := s.depth
  apply expect_le (has_flips _)
  intro w hw
  have := mem_flips.mp hw
  calc
    _ ≤ ∑ y ∈ active b t, fourier.path t y w * F (ancestor t y w) := by
      apply sum_le_sum
      intro y hy
      rw [pay,fee_zero,pow_zero,one_mul,edge]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (fourier.bounds _ _ _).1
        (pow_le_one₀ constants.1.le constants.2.1.le)) (q _ (ancestor_at (by omega) hy (by omega)))
    _ = _ := by rw [Kernel.forward _ (by omega),show t-w.length=n by omega]

theorem forward (s : Slice b m r t k) (a : n+k=t)
    (q : ∀ x ∈ active b n, 0 ≤ F x) :
    (𝔼 w ∈ flips k, ∑ y ∈ active b t, pay r t F w y) ≤ ∑ x ∈ active b n, F x := by
  induction r using Nat.strong_induction_on generalizing n k F with
  | ind r ih =>
    by_cases p : 0 < r
    · have := s.depth
      have l : b ≤ n := by omega
      rw [divide s p]
      apply le_trans _ (packet_bound k l q)
      apply sum_le_sum
      intro h _
      apply sum_le_sum
      intro j hj
      rw [separate p hj a,layer]
      apply expect_le_expect
      intro v hv
      have d := mem_lengths.mp hj
      have := readout_min j
      exact ih (r-(h+j)) (by omega) (lower_rest s (by omega)) (by omega)
        (packet_nonneg l q (mem_flips.mp hv))
    obtain rfl := Nat.eq_zero_of_not_pos p
    exact forward_base s a q

end
end ConjectureLab.Collatz.LinearRoute
