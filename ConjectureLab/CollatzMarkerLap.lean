module

public import ConjectureLab.CollatzMarkerOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cutting and comparing proper segments of a finite lap

A lap is specified only up to the return time. At a record pair,
different positions have different right endpoints even after
independent rescalings by powers of three. In particular the lap
is simple.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {X : ℕ → ℕ} {p u i j : ℕ}

structure Lap (X : ℕ → ℕ) (p u : ℕ) : Prop where
  edge : ∀ i < p, Allowed (X i) (X (i+1))
  loop : X p = X 0
  total : weight X p = u

def Simple (X : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ i j, i < j → j < p → X i ≠ X j

theorem Lap.slice (h : Lap X p u) (lo : i ≤ j) (hi : j ≤ p) :
    ∃ t d, i+t = j ∧ weight X i+d = weight X j ∧ Passage (fun _ => True) (X i) t d 0 (X j) := by
  induction j,lo using Nat.le_induction with
  | base => exact ⟨0,0,rfl,rfl,.start trivial⟩
  | succ j _ ih =>
    obtain ⟨t,d,len,num,path⟩ := ih (by omega)
    refine ⟨t+1,d+rise (X j) (X (j+1)),by omega,?_,.binary path (h.edge j hi) trivial⟩
    rw [weight_next]
    omega

theorem Lap.split (h : Lap X p u) (lo : i < j) (hi : j < p) :
    ∃ q t d e, 0 < q ∧ q < p ∧ i+q = j ∧ weight X i+d = weight X j ∧
      q+t = p ∧ d+e = u ∧ Passage (fun _ => True) (X i) q d 0 (X j) ∧
        Passage (fun _ => True) (X j) t e 0 (X i) := by
  obtain ⟨q,d,m,n,l⟩ := h.slice lo.le hi.le
  obtain ⟨s,f,o,a,r⟩ := h.slice hi.le le_rfl
  obtain ⟨t,b,c,v,k⟩ := h.slice (Nat.zero_le i) (by omega)
  rw [h.loop] at r
  rw [h.total] at a
  rw [show weight X 0 = 0 by simp [weight]] at v
  exact ⟨q,s+t,d,f+b,by omega,by omega,m,n,by omega,by omega,l,r.then_path k⟩

theorem Lap.order (h : Lap X p u) (r : Record p u) (lo : i < j) (hi : j < p) (v : ℕ) :
    (3^v < 2^(j-i) ∧ 3^v*(X j+1) < 3^(weight X j-weight X i)*(X i+1)) ∨
    (2^(j-i) < 3^v ∧ 3^(weight X j-weight X i)*(X i+1) < 3^v*(X j+1)) := by
  obtain ⟨q,t,d,e,pos,short,len,num,sum,tot,l,k⟩ := h.split lo hi
  rw [show j-i=q by omega,show weight X j-weight X i=d by omega]
  exact r.sign l k sum tot short pos v

theorem Lap.separated (h : Lap X p u) (r : Record p u) (lo : i < j) (hi : j < p)
    (a b : ℕ) : 3^a*(X i+1) ≠ 3^b*(X j+1) := by
  obtain ⟨_,_,_,_,pos,short,_,_,sum,tot,l,k⟩ := h.split lo hi
  exact r.separated l k sum tot short pos a b

theorem Lap.simple (h : Lap X p u) (r : Record p u) : Simple X p := by
  intro i j lo hi
  simpa using h.separated r lo hi 0 0

theorem Lap.bounded (h : Lap X p u) (r : Record p u) {B : ℕ}
    (bound : ∀ i < p, X i ≤ B) : p ≤ B+1 := by
  have inj : Set.InjOn X (range p) := by
    intro i mi j mj eq
    rcases lt_trichotomy i j with l | e | g
    · exact (h.simple r i j l (mem_range.mp mj) eq).elim
    · exact e
    · exact (h.simple r j i g (mem_range.mp mi) eq.symm).elim
  have sub : (range p).image X ⊆ range (B+1) := by
    intro i mi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp mi
    exact mem_range.mpr (Nat.lt_succ_of_le (bound j (mem_range.mp hj)))
  have a := card_le_card sub
  rwa [card_image_of_injOn inj,card_range,card_range] at a


end
end Markers
end ConjectureLab.Collatz
