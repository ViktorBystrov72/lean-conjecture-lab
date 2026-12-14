module

public import ConjectureLab.CollatzSparseClosed
public import ConjectureLab.CollatzCycleRowMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The number of blocks on a full lap

A short repetition forces the least period to be short. On a longer
lap use the polynomial bound for one odd vertex, leaving the starting
point and the partition completely unrestricted.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem lap_no_short (a : Periods.Lap x p) (lt : l < p) : ¬Short l x p := by
  rintro ⟨i,q,pq,ql,endpt,eq⟩
  have v : orbit shortcut i x ∈ Periods.vertices x p :=
    mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  rw [shortcut_orbit_add] at eq
  exact (lt_of_le_of_lt ql lt).not_ge (a.least v pq eq)

theorem lap_small (a : Periods.Lap x p) :
    ∃ s, s < p ∧ orbit shortcut s x ≤ 16*p^16 := by
  obtain ⟨y,mem,size⟩ := CycleRows.small_vertex a
  obtain ⟨s,ms,rfl⟩ := mem_image.mp (mem_filter.mp mem).1
  exact ⟨s,mem_range.mp ms,(Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans
    (size.trans (CycleRows.depth_le a))⟩

theorem RationalCase.cycles (S : RationalCase) (l d : ℕ) (pd : 0 < d) :
    ∃ C : ℕ, ∀ x p k, Periods.Lap x p → Blocks l k x p → p^d ≤ C*2^k := by
  obtain ⟨C,f⟩ := S.closed l d pd
  refine ⟨C+l^d,?_⟩
  intro x p k a e
  rcases le_or_gt p l with le|lt
  · exact ((Nat.pow_le_pow_left le d).trans (Nat.le_add_left _ _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  obtain ⟨s,sp,small⟩ := lap_small a
  have b := f x p k p 0 s a.pos a.long rfl sp.le small
    (by rw [pow_zero,one_mul,a.loop]) e (lap_no_short a lt)
  exact b.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end
end Sparse
end ConjectureLab.Collatz
