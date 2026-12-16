module

public import ConjectureLab.CollatzSevenLattice
import Mathlib.Tactic.Linarith

/-!
# Distinct visits to 7 modulo 16 on ordinary Collatz paths

First extract a simple segment of odd inputs. A repeat supplies a shorter
closed segment, so the final result permits repeated values.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven
noncomputable section
open Finset Real Periods

variable {x k t d i j : ℕ}

/-- Embed a simple odd segment into the original path. The endpoints can
be even and need not coincide. -/
theorem odd_segment (h : High H x k) (c : counts k x = (t,d)) (p : 0 < d)
    (simple : Set.InjOn (fun i => orbit step i x) (range k)) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ (∀ i < d, H ≤ Y i) ∧ Set.InjOn Y (range d) ∧
      (∀ i < d, ∃ j < k, Y i = orbit step j x) ∧
      3*(H:ℝ)*(log (orbit step k x) - log x + gap t d) ≤ weight Y d := by
  obtain ⟨Y,T,r,inj,loc,a⟩ := h.simple_inputs (by decide) c p simple
  have low (i : ℕ) (l : i < d) : H ≤ Y i := by
    obtain ⟨j,v,z⟩ := loc i l
    rw [z]
    exact h j v.le
  refine ⟨Y,T,r,low,inj,loc,?_⟩
  rw [a,mul_sum,weight]
  exact sum_le_sum fun i u => mass_charge (low i (mem_range.mp u))

def Witness (x k : ℕ) : Prop :=
  ∃ (d : ℕ) (Y T : ℕ → ℕ), Run Y T ∧ (∀ i < d, H ≤ Y i) ∧ Set.InjOn Y (range d) ∧
    (∀ i < d, ∃ j < k, Y i = orbit step j x) ∧ d ≤ 10^12 ∧ 6365666400 ≤ weight Y d

theorem Witness.part (l : i+j ≤ k) (f : Witness (orbit step i x) j) : Witness x k := by
  obtain ⟨d,Y,T,r,b,u,a,q,g⟩ := f
  refine ⟨d,Y,T,r,b,u,fun t p => ?_,q,g⟩
  obtain ⟨s,z,y⟩ := a t p
  exact ⟨i+s,by omega,by rwa [travel]⟩

theorem witness (h : High H x k) (p : 0 < k) (w : k < deadline)
    (c : counts k x = (t,d)) (g : 0 ≤ gap t d) (e : x ≤ orbit step k x) :
    Witness x k := by
  induction k using Nat.strong_induction_on generalizing x t d with
  | ind k ih =>
    by_cases b : Set.InjOn (fun i => orbit step i x) (range k)
    · obtain ⟨s,q,l⟩ := path_lower h p w c g e
      obtain ⟨Y,T,r,a,u,z,v⟩ := odd_segment h c s b
      exact ⟨d,Y,T,r,a,u,z,q,l.trans v⟩
    have rep : ∃ i j : ℕ, i < j ∧ j < k ∧ orbit step i x = orbit step j x := by
      by_contra f
      apply b
      intro i a j z v
      rcases lt_trichotomy i j with l|l|l
      · exact (f ⟨i,j,l,mem_range.mp z,v⟩).elim
      · exact l
      exact (f ⟨j,i,l,mem_range.mp a,v.symm⟩).elim
    obtain ⟨i,j,l,m,a⟩ := rep
    have s : i+(j-i) ≤ k := by omega
    have f := h.part s
    have y : orbit step (j-i) (orbit step i x) = orbit step i x := by
      rw [← travel,Nat.add_sub_of_le l.le,← a]
    obtain ⟨t',d',u⟩ : ∃ t' d', counts (j-i) (orbit step i x) = (t',d') := ⟨_,_,rfl⟩
    exact Witness.part s (ih (j-i) (by omega) f (by omega) (by omega) u
      (return_gap f u y) y.ge)

def sevens (x k : ℕ) := ((range k).image (fun i => orbit step i x)).filter (fun y => y % 16 = 7)

theorem Witness.population (f : Witness x k) : 102000000 ≤ (sevens x k).card := by
  obtain ⟨d,Y,T,r,b,u,a,q,g⟩ := f
  refine (many_ends r b u q g).trans (card_le_card_of_injOn Y ?_ (u.mono (filter_subset _ _)))
  intro i h
  obtain ⟨v,p⟩ := mem_filter.mp h
  obtain ⟨j,l,z⟩ := a i (mem_range.mp v)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr l,z.symm⟩,p⟩

theorem paradoxical (h : High H x k) (p : 0 < k) (w : k < deadline)
    (c : counts k x = (t,d)) (g : 0 ≤ gap t d) (e : x ≤ orbit step k x) :
    102000000 ≤ (sevens x k).card :=
  (witness h p w c g e).population

theorem returning (h : High H x k) (p : 0 < k) (w : k < deadline)
    (e : orbit step k x = x) : 102000000 ≤ (sevens x k).card := by
  obtain ⟨t,d,c⟩ : ∃ t d, counts k x = (t,d) := ⟨_,_,rfl⟩
  exact paradoxical h p w c (return_gap h c e) e.ge

theorem first_length (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    102000000 ≤ (sevens x 355504839929).card :=
  returning h (by decide) (by decide) e

end
end ConjectureLab.Collatz.Returns.Seven
