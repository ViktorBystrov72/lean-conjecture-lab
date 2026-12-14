module

public import ConjectureLab.CollatzPeakModified
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounding all arrivals at the base of the modified cycle

A depth-20 inverse certificate is checked at every phase. An
allowed start has reached the modified cycle by time 20. Reducing
a later visit by whole laps can only increase its slope.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

variable {a b c d e f i j k n p q s t u v w x y z : ℕ}

open Finset

def phase (j : ℕ) := orbit modified (27-j) base

def InPool (x : ℕ) : Prop :=
  ∃ i < 27, orbit modified 20 x = orbit modified i base

theorem modified_lap : orbit modified 27 base = base ∧ countOdd 27 base = 17 ∧
    ∀ i ∈ Icc 1 26, orbit modified i base ≠ base := by
  decide +kernel

theorem modified_side : modified base = 303975493 ∧ orbit modified 20 side = modified base ∧
    countOdd 20 side = 13 ∧
    ∀ i ∈ range 20, ∀ j ∈ range 27, orbit modified i side ≠ orbit modified j base := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem modified_check :
    ∀ j ∈ range 27, checkBound 20 (phase j) (2^j) (3^countOdd j (phase j)) = true := by
  decide +kernel

theorem InPool.repeat (a : InPool x) (l : 20 ≤ t) :
    orbit modified (t+27) x = orbit modified t x := by
  obtain ⟨i,_,e⟩ := a
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [add_assoc,modified_add,modified_add 20,e,← modified_add,← modified_add i w,
    show i+(w+27)=27+(i+w) by omega,modified_add 27,modified_lap.1]

theorem before_return (a : InPool x) (l : t < 47) (e : orbit modified t x = base) :
    3^countOdd t x ≤ 2^t := by
  by_cases b : t ≤ 20
  · have c := modified_check 0 (by decide)
    rw [show phase 0 = base from modified_lap.1] at c
    simpa [countOdd] using check_correct b e c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge b)
  have h : orbit modified 20 x = phase j := by
    rw [phase,← e,← modified_add,show 20+j+(27-j)=20+27 by omega,
      a.repeat (by decide)]
  rw [count_add,h,pow_add,pow_add]
  exact check_correct (by decide : 20 ≤ 20) h (modified_check j (mem_range.mpr (by omega)))

theorem all_returns (a : InPool x) (e : orbit modified t x = base) :
    3^countOdd t x ≤ 2^t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases b : t < 47
    · exact before_return a b e
    have s : 20 ≤ t-27 := by omega
    have f := a.repeat s
    rw [Nat.sub_add_cancel (by omega : 27 ≤ t),e] at f
    have g := ih (t-27) (by omega) f.symm
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 27 ≤ t),count_add,f.symm,
      modified_lap.2.1,pow_add]
    exact (Nat.mul_le_mul g (by decide : 3^17 ≤ 2^27)).trans_eq
      (by rw [← pow_add,Nat.sub_add_cancel (by omega : 27 ≤ t)])

end
end Peaks
end ConjectureLab.Collatz
