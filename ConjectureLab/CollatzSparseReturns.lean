module

public import ConjectureLab.CollatzSparseCycles
public import ConjectureLab.CollatzMarkerTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The true portion of a record return

The number of blocks only charges genuine shortcut steps. The length
on the other side also counts all the appended digit deletions.
Record separation excludes every repetition on the genuine segment.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

theorem return_no_short (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (l : ℕ) : ¬Short l x t := by
  rintro ⟨i,q,pq,_,le,eq⟩
  have len := a.length
  have tail := a.tail
  apply a.simple b i (i+q) (by omega) (by omega)
  rw [Markers.track_first x t (by omega : i ≤ t),Markers.track_first x t le,eq]

theorem return_small (a : Markers.Return p u x t r y) (b : Markers.Record p u) :
    ∃ s, s < t ∧ orbit shortcut s x ≤ 16*p^16 := by
  obtain ⟨m,s,g⟩ := a.bottom
  refine ⟨s,g.index,?_⟩
  rw [g.value]
  exact ((g.band a b.gap).upper b.gap).trans ((Markers.cap_bound b.gap).trans
    (Nat.mul_le_mul_right _ (by decide : 6 ≤ 16)))

theorem RationalCase.returns (S : RationalCase) (l d : ℕ) (pd : 0 < d) :
    ∃ C : ℕ, ∀ x p k t u r y, Markers.Return p u x t r y → Markers.Record p u →
      Blocks l k x t → p^d ≤ C*2^k := by
  obtain ⟨C,f⟩ := S.closed l d pd
  refine ⟨C,?_⟩
  intro x p k t u r y a b e
  obtain ⟨s,st,small⟩ := return_small a b
  exact f x p k t r s (by have := a.odd; omega) (by have := a.length; omega)
    a.length st.le small (by rw [a.segment.1]; exact a.low.le) e (return_no_short a b l)

end
end Sparse
end ConjectureLab.Collatz
