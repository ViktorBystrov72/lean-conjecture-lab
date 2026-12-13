module

public import ConjectureLab.CollatzTallyPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Time differences between coded visits

Take two coded visits. Between them count the first visit and
exclude the last. This count determines their displacement in
reference phase modulo the reference period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X Y : ℕ → ℕ} {p u i j t q v : ℕ}

theorem schedule (c : Base X p u) (hi : ∀ k ≤ t, High X p (Y k))
    (walk : ∀ k < t, Allowed (Y k) (Y (k+1)))
    (li : i < p) (lj : j < p) (start : Code (X i) (Y 0)) (finish : Code (X j) (Y t)) :
    (i+t)*u + total X p Y t ≡ j*u [MOD p] := by
  obtain ⟨ei,a,first⟩ := start
  obtain ⟨ej,b,last⟩ := finish
  have atStart := code_level c (hi 0 (Nat.zero_le _)) li ei first
  have atEnd := code_level c (hi t le_rfl) lj ej last
  have path := count c.toLap (fun k lt => hi k lt.le) walk
  have init := level c li.le
  have final := level c lj.le
  have e : ((i+t)*u + total X p Y t) + p*(weight X j+b) =
      j*u + p*(weight X i+a+weight Y t) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  unfold Nat.ModEq
  simpa only [Nat.add_mul_mod_self_left] using congrArg (fun n => n%p) e

theorem consecutive (c : Base X p u) (hi : ∀ k ≤ t, High X p (Y k))
    (walk : ∀ k < t, Allowed (Y k) (Y (k+1))) (pos : 0 < t)
    (li : i < p) (lj : j < p) (start : Code (X i) (Y 0)) (finish : Code (X j) (Y t))
    (none : ∀ k, 0 < k → k < t → ¬ Seen X p (Y k)) :
    (i+t)*u + 1 ≡ j*u [MOD p] := by
  have eq : total X p Y t = 1 := by
    unfold total
    rw [sum_eq_single_of_mem 0 (mem_range.mpr pos)]
    · exact one c ⟨i,li,start⟩
    · exact fun k hk ne => zero (none k (Nat.pos_of_ne_zero ne) (mem_range.mp hk))
  rw [← eq]
  exact schedule c hi walk li lj start finish

theorem unique_time (c : Base X p u) (d : Lap Y q v) (hi : ∀ j < q, High X p (Y j))
    (unit : q*u+1=p*v) : ∃! j, j < q ∧ Seen X p (Y j) := by
  classical
  have s : (times X p Y q).card = 1 := by have := positions c d hi; omega
  obtain ⟨j,eq⟩ := card_eq_one.mp s
  have mem (k : ℕ) : k < q ∧ Seen X p (Y k) ↔ k=j := by
    have iff : k ∈ times X p Y q ↔ k=j := by rw [eq,mem_singleton]
    simpa only [times,mem_filter,mem_range] using iff
  exact ⟨j,(mem j).mpr rfl,fun k h => (mem k).mp h⟩

end
end Tally
end ConjectureLab.Collatz
