module

public import ConjectureLab.CollatzHarmonicAtoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A scalar limit detecting escape

The limit counts one balance weight per primitive class. Every
positive orbit without repetition forces a strictly positive
limit, and a repeating orbit contributes zero.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem survival_mass (x : ℕ) : survival x ≤ massLimit := by
  classical
  rcases Nat.eq_zero_or_pos x with rfl | px
  · rw [survival_balance.zero_start (by decide)]
    exact mass_nonnegative
  by_cases inj : InjectiveOrbit x
  · obtain ⟨z,h,l⟩ := head_weight px inj
    exact l.trans (by simpa only [atom,ite_eq_left h] using atom_bound z)
  rw [survival_balance.zero_of_repeat (by decide) px inj]
  exact mass_nonnegative

theorem mass_zero_iff : massLimit = 0 ↔ NoEscape := by
  refine ⟨fun e x px inj => ?_,fun h => ?_⟩
  · exact ((survival_positive_iff px).mpr inj).not_ge ((survival_mass x).trans_eq e)
  have z : atom = fun _ => 0 := by
    funext x
    rw [atom]
    split
    · rename_i b
      exact survival_balance.zero_of_repeat (by decide) b.prim.pos (h x b.prim.pos)
    · rfl
  rw [massLimit,z,tsum_zero]

theorem mass_positive_iff :
    0 < massLimit ↔ ∃ x : ℕ, 0 < x ∧ InjectiveOrbit x := by
  rw [lt_iff_le_and_ne,and_iff_right mass_nonnegative,ne_comm,Ne,mass_zero_iff,NoEscape]
  push Not
  rfl

theorem no_escape_iff : NoEscape ↔ Tendsto row atTop (nhds 0) :=
  ⟨fun h => (mass_zero_iff.mpr h) ▸ row_limit,fun h =>
    mass_zero_iff.mp (tendsto_nhds_unique row_limit h)⟩

theorem vanishing_subsequence {f : ℕ → ℕ} (lim : Tendsto f atTop atTop)
    (small : Tendsto (fun i => row (f i)) atTop (nhds 0)) : NoEscape :=
  mass_zero_iff.mp (tendsto_nhds_unique (row_limit.comp lim) small)

theorem small_rows_iff : NoEscape ↔
    ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∃ d ≥ k, row d < ε := by
  refine ⟨fun h ε e k => ?_,fun h => ?_⟩
  · exact ((eventually_ge_atTop k).and
      ((no_escape_iff.mp h).eventually (gt_mem_nhds e))).exists
  apply mass_zero_iff.mp
  by_contra a
  have p := mass_nonnegative.lt_of_ne (Ne.symm a)
  obtain ⟨k,b⟩ := eventually_atTop.1 (row_limit.eventually (lt_mem_nhds (half_lt_self p)))
  obtain ⟨d,l,e⟩ := h _ (half_pos p) k
  exact (b d l).not_ge e.le

end
end OddMass
end ConjectureLab.Collatz
