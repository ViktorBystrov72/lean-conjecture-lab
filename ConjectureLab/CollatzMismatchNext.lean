module

public import ConjectureLab.CollatzPalindromeSharp
public import ConjectureLab.CollatzRecordStepPeriod
public import ConjectureLab.CollatzPeakRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The record immediately after the first one in a given tolerance
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem record_rank (a : Markers.Record p u) : rank p = u :=
  Palindrome.rank_iff.mpr ⟨(good a).le,Peaks.record_small a⟩

/-- q is the first positive record close enough for 2n+1, and p is its successor. -/
structure Schedule (n p u q v : ℕ) : Prop where
  first : RecordSteps.First (2*n+1) q v
  pair : Neighbor p u q v

theorem schedule (n : ℕ) : ∃ p u q v, Schedule n p u q v := by
  obtain ⟨q,v,f⟩ := first_exists (show 0 < 2*n+1 by omega)
  obtain ⟨p,u,g⟩ := Peaks.next_record f.recd
  exact ⟨p,u,q,v,f,g⟩

end
end ConjectureLab.Collatz.Mismatch
