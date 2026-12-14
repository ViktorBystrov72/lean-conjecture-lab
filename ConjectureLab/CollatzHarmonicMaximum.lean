module

public import ConjectureLab.CollatzHarmonicPeak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The maximum converges to an attained balance weight

If the limit is positive, some primitive class attains it.
If the limit is zero, every positive orbit repeats.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem weight_peak (px : 0 < x) (pd : 0 < d) : weight d x ≤ peak d := by
  obtain ⟨_,_,_,b⟩ := peak_spec pd
  exact b _ px

theorem peak_source (pd : 0 < d) : ∃ x, Active d x ∧ weight d x = peak d := by
  obtain ⟨y,h,e,_⟩ := peak_spec pd
  obtain ⟨x,a⟩ := chosen_exists h
  exact ⟨x,⟨y,a⟩,a.weight_eq.trans e.symm⟩

theorem peak_lt (pd : 0 < d) (l : d < n) : peak n < peak d := by
  obtain ⟨x,⟨y,a⟩,e⟩ := peak_source (pd.trans l)
  rw [← e]
  exact (weight_strict a.leader.pos l).trans_le (weight_peak a.leader.pos pd)

theorem peak_pos (pd : 0 < d) : 0 < peak d :=
  (weight_pos (by decide : 0 < 1) d).trans_le (weight_peak (by decide) pd)

def peakLimit : ℝ := ⨅ d, peak (d+1)

theorem peak_converges : Tendsto peak atTop (nhds peakLimit) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_atTop_ciInf (f := fun d => peak (d+1)) ?_ ?_
  · exact antitone_nat_of_succ_le fun n => (peak_lt (Nat.succ_pos n) (Nat.lt_succ_self _)).le
  · exact ⟨0,by rintro _ ⟨i,rfl⟩; exact (peak_pos (Nat.succ_pos i)).le⟩

theorem survival_le_peak (px : 0 < x) : survival x ≤ peakLimit :=
  le_of_tendsto_of_tendsto (weight_limit px) peak_converges
    ((eventually_ge_atTop 1).mono fun _ l => weight_peak px l)

theorem peak_attained (p : 0 < peakLimit) :
    ∃ x, Head x ∧ survival x = peakLimit := by
  classical
  obtain ⟨k,h⟩ := threshold_exists p
  obtain ⟨d,l,e⟩ := ((eventually_ge_atTop 1).and (sources_stable h)).exists
  have q : peakLimit ≤ peak (d+1) := le_of_tendsto peak_converges
    ((eventually_gt_atTop (d+1)).mono fun _ v => (peak_lt (Nat.succ_pos d) v).le)
  obtain ⟨y,m,w,_⟩ := peak_spec l
  obtain ⟨z,t⟩ := chosen_exists m
  have s : z ∈ sources d peakLimit := mem_sources.mpr
    ⟨⟨_,t⟩,by rw [t.weight_eq,← w]; exact q.trans_lt (peak_lt l (Nat.lt_succ_self d))⟩
  rw [e] at s
  obtain ⟨a,r⟩ := (mem_filter.mp s).2
  exact ⟨z,a,(survival_le_peak a.prim.pos).antisymm r⟩

theorem peak_zero_iff : peakLimit = 0 ↔ NoEscape := by
  refine ⟨fun e x px inj => ?_,fun no => ?_⟩
  · exact ((survival_positive_iff px).mpr inj).not_ge ((survival_le_peak px).trans_eq e)
  have p : 0 ≤ peakLimit := (survival_bounds 1).1.trans (survival_le_peak (by decide))
  refine le_antisymm (le_of_not_gt fun a => ?_) p
  obtain ⟨x,h,e⟩ := peak_attained a
  exact no x h.prim.pos ((survival_positive_iff h.prim.pos).mp (e.symm ▸ a))

end
end OddMass
end ConjectureLab.Collatz
