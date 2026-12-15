module

public import ConjectureLab.CollatzIncrementRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact finite maximum of the relative increases
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def maximum (d : ℕ) : ℝ := ⨆ x, rate d x

theorem run_bound (d : ℕ) :
    rate d (runStart d) = 1 / (runStart d : ℝ) := by
  apply run_rate (rate_live (run_positive d)).1
  rw [runStart,Nat.sub_add_cancel (Nat.two_pow_pos _)]

theorem maximum_spec (d : ℕ) : ∃ x ≤ runStart d,
    maximum d = rate d x ∧ ∀ y, rate d y ≤ maximum d := by
  have a : runStart d ∈ range (runStart d + 1) := mem_range.mpr (Nat.lt_succ_self _)
  obtain ⟨x,h,m⟩ := exists_max_image _ (rate d) ⟨_,a⟩
  have upper (y : ℕ) : rate d y ≤ rate d x := by
    rcases le_total y (runStart d) with l|l
    · exact m y (mem_range.mpr (Nat.lt_succ_of_le l))
    refine (rate_le d y).trans (le_trans ?_ (m _ a))
    rw [run_bound]
    exact one_div_le_one_div_of_le
      (by exact_mod_cast (rate_live (run_positive d)).pos) (by exact_mod_cast l)
  have e : maximum d = rate d x := le_antisymm (ciSup_le upper)
    (le_ciSup (show BddAbove (Set.range (rate d)) from
      ⟨_,by rintro _ ⟨y,rfl⟩; exact upper y⟩) x)
  exact ⟨_,Nat.le_of_lt_succ (mem_range.mp h),e,fun y => (upper y).trans_eq e.symm⟩

theorem rate_bound (d x : ℕ) : rate d x ≤ maximum d := by
  obtain ⟨_,_,_,h⟩ := maximum_spec d
  exact h x

theorem maximum_pos (d : ℕ) : 0 < maximum d :=
  (run_positive d).trans_le (rate_bound _ _)

theorem maximum_steps : Antitone maximum := by
  intro i j l
  obtain ⟨x,_,h,_⟩ := maximum_spec j
  exact h.trans_le ((rate_steps x l).trans (rate_bound i x))

theorem restrict (h : 0 < c) (l : c ≤ rate d x) :
    x ∈ range (Nat.ceil (1/c)+1) := by
  have p := (rate_live (h.trans_le l)).pos
  have b := l.trans (rate_le d x)
  rw [le_div_iff₀ (by positivity),mul_comm,← le_div_iff₀ h] at b
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast b.trans (Nat.le_ceil _)))

end
end ConjectureLab.Collatz.Increments
