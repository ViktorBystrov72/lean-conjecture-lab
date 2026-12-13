module

public import ConjectureLab.CollatzCycleRowDyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# What a tail of small dyadic scores would imply

A bound on the entire tail forces the limiting harmonic sum
to vanish. A little-o estimate on the dyadic depths would
supply such a bound. Neither estimate is proved here.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem dyadic_depth : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) tendsto_id

theorem test_repeats (t : Test k) : NoEscape := by
  apply mass_zero_iff.mp
  by_contra bad
  have p := mass_nonnegative.lt_of_ne (Ne.symm bad)
  have a := (row_limit.comp dyadic_depth).eventually (lt_mem_nhds (half_lt_self p))
  let c := 16*(factor*(massLimit/2))^16
  have pc : 0 < c := by have := factor_pos; unfold c; positivity
  have high := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp dyadic_depth).const_mul_atTop pc
  obtain ⟨j,l,h,g⟩ := ((eventually_ge_atTop k).and (a.and (high.eventually (eventually_ge_atTop 1)))).exists
  let d := (2:ℕ)^j
  have f : 1 ≤ (d:ℝ) := by exact_mod_cast (Nat.two_pow_pos j : 1 ≤ 2^j)
  have grow : (d:ℝ) ≤ (d:ℝ)^15 := le_self_pow₀ f (by decide)
  have b : c ≤ 16*(factor*row d)^16 := by
    have := factor_pos
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h.le factor_pos.le) 16
  exact (t.bound j l).not_ge (le_trans g (mul_le_mul b grow (zero_le_one.trans f) (pc.le.trans b)))

theorem test_of_rate
    (a : Tendsto (fun j : ℕ => let d := (2:ℕ)^j; row d^16*(d:ℝ)^15) atTop (nhds 0)) :
    ∃ k, Test k := by
  have l := a.const_mul (16*factor^16)
  rw [mul_zero] at l
  obtain ⟨k,z⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨k,⟨fun j le => ?_⟩⟩
  apply lt_of_eq_of_lt _ (z j le)
  dsimp only [score]
  ring

end
end CycleRows
end ConjectureLab.Collatz
