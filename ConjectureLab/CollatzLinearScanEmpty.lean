module

public import ConjectureLab.CollatzLinearScanThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The empty scan is a minimum over forward images

Even inputs only double the image of a smaller input.
The exact global maximum comes from a leader, so emptiness
can be checked without sorting or testing partners.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

open Occupancy

theorem unequal (px : 0 < x) (pd : 0 < d) (M : ℕ) :
    orbit grow d x ≠ 3^d*M := by
  intro e
  apply Frontier.unit_at px pd
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ pd.ne') _

theorem scan_empty (pm : 0 < M) (pd : 0 < d) :
    scan d M = ∅ ↔ peak d ≤ 1/(M:ℝ) := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro e
    by_contra! l
    obtain ⟨x,⟨y,a⟩,t⟩ := peak_source pd
    exact e x (scan_iff.mpr ⟨a.leader,(threshold_iff a.leader.pos pm).mp (l.trans_eq t.symm)⟩)
  intro t x hx
  obtain ⟨a,l⟩ := scan_iff.mp hx
  exact ((threshold_iff a.pos pm).mpr l).not_ge ((weight_peak a.pos pd).trans t)

theorem empty_iff (pm : 0 < M) (pd : 0 < d) :
    scan d M = ∅ ↔ ∀ x < M, 0 < x → 3^d*M < orbit grow d x := by
  constructor
  · intro e x _ px
    have a := (weight_peak px pd).trans ((scan_empty pm pd).mp e)
    exact lt_of_le_of_ne (le_of_not_gt (mt (threshold_iff px pm).mpr a.not_gt))
      (unequal px pd M).symm
  intro h
  exact eq_empty_iff_forall_notMem.mpr fun x hx =>
    (scan_iff.mp hx).2.not_ge (h x (mem_range.mp (mem_filter.mp hx).1) (scan_iff.mp hx).1.pos).le

theorem empty_later (pm : 0 < M) (pd : 0 < d) (l : d ≤ n) (e : scan d M = ∅) :
    scan n M = ∅ := by
  rcases l.eq_or_lt with rfl|b
  · exact e
  exact (scan_empty pm (pd.trans b)).mpr
    ((peak_lt pd b).le.trans ((scan_empty pm pd).mp e))

end
end LinearScan
end ConjectureLab.Collatz
