module

public import ConjectureLab.CollatzSparseFrameInput
public import ConjectureLab.CollatzSparseScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From a semistable no-batch premise to sparse trajectory bounds

All choices of dimension, partition and weight layout are made
after the common exceptional set. The initial cutoff absorbs both
the short-word condition and the loss from archimedean block sums.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset HeightIncrements Real
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive

noncomputable section

variable {m n d x t k p r u y : ℕ}

theorem instance_of_path {i : ℕ} (hm : 2 ≤ m)
    (cut : 2^polynomialCut m ≤ log (parameter t))
    (le : n ≤ m) (px : 0 < x) (path : Path n i x t)
    (gain : 17/10*h x < h (orbit shortcut t x)+(t:ℝ)/2048) :
    InstanceAt m (log (parameter t)) := by
  have hn := Scale.large_dimension path px gain
  have long := cut_length hm cut
  have big : 2^14*n ≤ t := le_trans
    (Nat.mul_le_mul_left _ (le.trans (Nat.le_self_pow (by decide) m))) long
  have pt : 0 < t := lt_of_lt_of_le (by positivity) big
  obtain ⟨T⟩ := path.expand (by omega)
  obtain ⟨j,fe,fo,c⟩ := Scale.active path px pt big gain
  have fit : Scale.Fits n x t j := ⟨hn,pt,fe,fo,c⟩
  have pos (r : Fin n) : 0 < T.Z r := by
    have := T.coeff_pos r
    unfold Table.Z value
    positivity
  obtain ⟨b,hb,ub,L,X,s⟩ := point le long (fit.valid T).range_normalized
    (fit.boxes T).small pos
  exact ⟨cut,b,hb,ub.trans le,L,X,s⟩

theorem SemistableIntervalTheorem.cover (f : SemistableIntervalTheorem) :
    Scale.Cover polynomialScales := by
  intro m _
  rcases lt_or_ge m 2 with small|large
  · exact ⟨∅,by simp,fun n i x t le px path gain => False.elim
      (small.not_ge ((Scale.large_dimension path px gain).trans le))⟩
  obtain ⟨E,card,hit⟩ := f m large
  refine ⟨_,by rw [polynomialScales,ite_eq_right large.not_gt]; exact translated_card card,?_⟩
  intro n i x t le px path gain
  have pt : 0 < t := by
    by_contra! a
    obtain rfl := Nat.eq_zero_of_le_zero a
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  exact translated_hit pt fun cut b lo hi => hit b
    ⟨_,instance_of_path large cut le px path gain,lo,hi⟩

theorem NoBatch.cover (h : NoBatch) : Scale.Cover polynomialScales :=
  h.intervals.cover

theorem SemistableIntervalTheorem.budget (f : SemistableIntervalTheorem) (k : ℕ) :
    RunBound k (Scale.adaptive k) := by
  apply (elementary_run_bound k).better
  apply RunBound.better
  · intro x i d t n e px size few
    exact (e.elementary px size).trans
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) few))
  intro x i d t n e px size few
  have h := (f.cover.segment px e few).charged
  exact clock_budget px size (by push_cast; exact h) (oddSteps_le _ _)

namespace NoBatch

theorem budget (h : NoBatch) (k : ℕ) : RunBound k (Scale.adaptive k) :=
  h.intervals.budget k

theorem exclusion (h : NoBatch) (k : ℕ) :
    Scale.search k = none ↔ ¬Nontrivial k := (h.budget k).fast_exclusion

theorem size_bound (h : NoBatch) (px : 0 < x) (size : x < 2^n) (few : runs x t ≤ k) :
    let B := 2^(Scale.adaptive k)*n
    oddSteps t x+n ≤ B ∧ t+n < 2*B ∧ t+oddSteps t x+2*n < 3*B ∧
      ∀ s ≤ t, orbit shortcut s x < 2^B :=
  (h.budget k).runs px size few

theorem prefix_growth (f : NoBatch) (px : 0 < x) (pt : 0 < t)
    (large : 68 ≤ bits t) (later : 2*bits (h x) ≤ bits t) :
    bits t^9 ≤ 2^127*bits (bits t)*(runs x t:ℝ)^8 :=
  (f.cover.run_prefix px le_rfl).transfer large (Scale.prefix_large px pt later)

theorem first (f : NoBatch) (e : Delays.Clock x t d)
    (pt : 0 < t+d) (large : 68 ≤ bits (↑(t+d):ℝ)) (later : 2*bits (h x) ≤ bits (↑(t+d):ℝ)) :
    Delays.Arrival x (t+d) ∧ bits (↑(t+d):ℝ)^9 ≤
      2^127*bits (bits (↑(t+d):ℝ))*(PrefixRuns.count t x:ℝ)^8 :=
  ⟨e.first.2,(f.cover.run_clock e le_rfl).2.transfer large (Scale.prefix_large e.pos pt later)⟩

theorem cycle (f : NoBatch) (px : 0 < x) (pp : 0 < p)
    (loop : orbit shortcut p x=x) (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(ABC.valleys p x:ℝ)^8 :=
  (f.cover.loop px pp loop le_rfl).transfer large (Scale.return_large_of_bits pp large)

theorem close (f : NoBatch) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x))
    (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(runs x t:ℝ)^8 :=
  (f.cover.run_failed px pp len le_rfl fail).transfer large
    (Scale.return_large_of_bits pp large)

theorem record (f : NoBatch) (a : Markers.Return p u x t r y)
    (b : Markers.Record p u) (large : 68 ≤ bits p) :
    bits p^9 ≤ 2^127*bits (bits p)*(runs x t:ℝ)^8 :=
  (f.cover.run_record a b le_rfl).transfer large
    (Scale.return_large_of_bits (record_pos a).2 large)

end NoBatch
end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
