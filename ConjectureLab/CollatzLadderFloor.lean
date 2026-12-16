module

public import ConjectureLab.CollatzLadderScore
import Mathlib.Tactic.Linarith

/-!
# A common floor below 14.4 times the verification scale

The score of the folded levels and the previous lower bound on the
number of high levels refer to exactly the same ordered odd inputs.
Neither bound needs a computation of height-one sources.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Periods

variable {m M x n k t : ℕ}

/-- A simple lap, with its period, its charge and its actual odd inputs. -/
theorem High.ordered_lap (h : High m x k) (pos : 0 < m) (c : counts k x = (t,n))
    (p : 0 < n) (e : orbit step k x = x)
    (simple : Set.InjOn (fun i => orbit step i x) (range k)) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ (∀ i, m ≤ orbit step i (Y 0)) ∧ Set.InjOn Y (range n) ∧
      Function.Periodic Y n ∧ gap t n = ∑ i ∈ range n, charge (Y i) ∧
      ∀ M, (exceed M Y n).card ≤ (largeOdds M x k).card := by
  obtain ⟨Y,T,r,inj,loc,a⟩ := h.simple_inputs pos c p simple
  rw [e,sub_self,zero_add] at a
  obtain ⟨j₀,l₀,y⟩ := loc 0 p
  refine ⟨Y,T,r,fun i => ?_,inj,Octave.odd_period r y c e,a,fun M => ?_⟩
  · rw [y,← travel]
    obtain ⟨j,l,b⟩ := lap_reduce (by omega) e (j₀+i)
    exact b ▸ h j l.le
  apply card_le_card_of_injOn Y _ (inj.mono (filter_subset _ _))
  intro i u
  obtain ⟨v,q⟩ := mem_filter.mp u
  obtain ⟨j,l,b⟩ := loc i (mem_range.mp v)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr l,by rw [← b]; exact ⟨r.odd i,q⟩⟩,b.symm⟩

theorem High.ladder_floor (a : High m x 355504839929) (p : 2^71 ≤ m)
    (e : orbit step 355504839929 x = x) :
    5*m < 72*2^71 := by
  have high : High (2^71) x 355504839929 := fun i hi => p.trans (a i hi)
  obtain ⟨i,b,_,f⟩ := high.low_odd (by decide) (by decide) e
  have q := (a i b.le).trans f.le
  obtain ⟨Y,T,r,h,inj,s,g,_⟩ := a.ordered_lap (by omega) (high.long_counts e)
    (by decide) e (high.simple_lap e)
  have z := Octave.cyclic r h p q (by decide : 12 ≤ 46) (by decide) (by decide) s inj
  have v := Octave.table
  have l : 1487445165985 ≤ 46*Octave.count m Y 137528045312 := by omega
  have w : (1487445165985:ℝ) ≤ 46*Octave.count m Y 137528045312 := by exact_mod_cast l
  have u := Ladder.cycle_score r h p s
  rw [← g] at u
  have t := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).1
  push_cast at u t
  by_contra! d
  have d' : 72*(2:ℝ)^71 ≤ 5*m := by exact_mod_cast d
  have gap_pos : 0 ≤ gap 217976794617 137528045312 := by linarith only [t]
  linarith only [u,w,t,mul_le_mul_of_nonneg_right d' gap_pos]

end ConjectureLab.Collatz.Returns
