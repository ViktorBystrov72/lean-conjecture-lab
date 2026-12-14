module

public import ConjectureLab.CollatzWheelScaleTest
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reconstructing the nine cumulative counts

Search the finite range from zero to twice n for a shifted
difference of two cuts. The count at the ninth cut is n, so this
procedure recovers the absolute counts as well.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w : ℕ}

def offsetAt (k : Signature) (n : ℕ) (j : Slot) : ℕ :=
  Nat.findGreatest (fun d => check k n j d = true) (2*n)

def readCount (k : Signature) (n : ℕ) (j : Slot) : ℕ :=
  n + offsetAt k n j - offsetAt k n 8

theorem Listing.bit (l : Listing X p u n w T) (j : Slot) :
    parityAt (signature X T n) n j = boundary X T n j % 2 := by
  unfold parityAt
  split
  next => rfl
  next h =>
    have e : j = 8 := Fin.ext (by change j.val=8; have := j.isLt; omega)
    rw [e,l.final_cut]

theorem small_count (X T : ℕ → ℕ) (n : ℕ) (j : Slot) :
    boundary X T n j ≤ n := cut_le _ _ _ _

theorem Listing.shifted (l : Listing X p u n w T) (s : Sharp p u) (j : Slot) :
    check (signature X T n) n j
      (n+boundary X T n j-boundary X T n (signature X T n).1) = true := by
  rw [check_iff,l.bit,l.bit]
  have b := small_count X T n (signature X T n).1
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega),Nat.cast_add]
  obtain ⟨a,u⟩ := l.relative s j
  unfold discrepancy remainderAt at a u
  unfold boundary
  constructor <;> linarith only [a,u]

theorem Listing.offset (l : Listing X p u n w T) (s : Sharp p u) (j : Slot) :
    offsetAt (signature X T n) n j =
      n+boundary X T n j-boundary X T n (signature X T n).1 := by
  have a := l.shifted s j
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨by have := small_count X T n j; omega,fun _ => a,?_⟩
  exact fun _ lt _ test => lt.ne (check_unique a test)

theorem Listing.recover (l : Listing X p u n w T) (s : Sharp p u) (j : Slot) :
    readCount (signature X T n) n j = boundary X T n j := by
  rw [readCount,l.offset s,l.offset s,l.final_cut]
  have := small_count X T n (signature X T n).1
  omega

end
end RecordWheel
end ConjectureLab.Collatz
