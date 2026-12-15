module

public import ConjectureLab.CollatzRouteDepth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting one common sequence of bounded widths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

namespace Kernel
variable (K : Kernel) (a : Rates)

def attenuated (n x : ℕ) (w : List Bool) := K.path n x w * a.r^hits n x w

theorem select (b n : ℕ) :
    ∃ w ∈ flips (n-b),
      (∑ x ∈ active b n, K.attenuated a n x w) ≤ ∑ x ∈ active b n, K.profile a b n x := by
  apply exists_le_of_expect_le (has_flips _)
  rw [expect_sum_comm]
  simp only [profile,evolve,attenuated,mul_one,le_refl]

theorem selection {ε : ℝ} (e : 0 < ε) :
    ∃ C J : ℕ, ∀ b : ℕ, 128 ≤ b → ∃ w : List Bool,
      b ≤ w.length ∧ w.length ≤ C*b*(readout b)^J ∧
      (∑ x ∈ active b (b+w.length), K.attenuated a (b+w.length) x w) < ε := by
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one e a.lt
  obtain ⟨J,hj⟩ := pow_unbounded_of_one_lt 2 a.gt
  obtain ⟨s,hs⟩ := exists_nat_gt ((2*J+2:ℝ)/a.κ)
  let t := s+4
  have ht : 2*J+2 ≤ a.κ*t := by
    have u := (div_lt_iff₀ a.κpos).mp hs
    rw [mul_comm a.κ]
    have q : (s:ℝ) ≤ t := by exact_mod_cast (show s ≤ t by unfold t; omega)
    exact u.le.trans (mul_le_mul_of_nonneg_right q a.κpos.le)
  refine ⟨2^(i+1+J*(t+1)),J,?_⟩
  intro b p
  let j := rounds J t b
  let n := 2^(i+1+j)*b
  obtain ⟨w,hw,q⟩ := K.select a b n
  have l : 2*b ≤ n := Nat.mul_le_mul_right _
    (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 1 ≤ i+1+j))
  have d : n ≤ 2^(i+1+J*(t+1))*b*(readout b)^J := overhead i J t b
  have m := mem_flips.mp hw
  refine ⟨w,by omega,by omega,?_⟩
  rw [show b+w.length = n by omega]
  exact lt_of_le_of_lt (q.trans (K.profile_sum a p i j
    (a.sufficient p (by unfold t; omega) hj.le ht))) hi

end Kernel

end
end ConjectureLab.Collatz.Route
