module

public import ConjectureLab.CollatzTransitionTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Realization of every transition before any given unit target

Every listed label occurs in any starting progression and above
any floor. For one label the shortcut time to the target, the
odd count and the initial ternary depth can be fixed for all
residues of a prescribed modulus.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {f : Entry} {v x M : ℕ}

def Uses (f : Entry) (x : ℕ) : Prop :=
  ∃ (i j : Slot) (a b : ℕ), word i=f.1 ∧ word j=f.2.1 ∧
    Hop 8192 (path x) f.2.2.1 i j a b ∧ oddSteps f.2.2.1 x+a=b+f.2.2.2

theorem Uses.listed (p : Uses f x) : f ∈ entries := by
  obtain ⟨i,j,a,b,l,r,w,e⟩ := p
  have dif := (w.difference (by decide)).1
  rw [path_weight] at dif
  have eq : entry i j f.2.2.1 = f := by
    unfold entry
    rw [l,r,show shift i j f.2.2.1 = f.2.2.2 by omega]
  rw [← eq]
  exact w.true_graph

theorem Uses.jump (p : Uses f x) : jumpTime x=f.2.2.1 := by
  obtain ⟨_,_,_,_,_,_,w,_⟩ := p
  exact w.jump

theorem Uses.values (p : Uses f x) :
    ∃ a b, x/3^a=f.1 ∧ nextVisit x/3^b=f.2.1 ∧ oddSteps (jumpTime x) x+a=b+f.2.2.2 := by
  obtain ⟨i,j,a,b,l,r,w,e⟩ := p
  unfold nextVisit
  rw [w.jump,← l,← r]
  exact ⟨a,b,w.first,w.last,e⟩

theorem realize (mem : f ∈ entries) (pm : 0 < M) (u : ¬3 ∣ v) (B : ℕ) :
    ∃ s d A, f.2.2.1 < s ∧ ∀ c, ∃ n, n ≡ c [MOD M] ∧ n/3^A=f.1 ∧
      Uses f n ∧ (∀ l ≤ f.2.2.1, B < orbit shortcut l n) ∧ Path s d n v := by
  obtain ⟨i,j,l,r,h⟩ := seed_check _ mem
  let Q := 8192+B+v+1
  obtain ⟨a,s,d,hi,all⟩ := target_head h.positive pm u (Q+f.2.2.2+f.2.2.1)
  have large {n} (w : n/3^a=seed i j f.2.2.1 f.2.2.2) :
      ∀ k ≤ f.2.2.1, Q ≤ path n k := high_block h.positive w (by omega)
  have longer : f.2.2.1 < s := by
    obtain ⟨n,_,w,_,p⟩ := all 0
    by_contra! le
    have b : Q ≤ orbit shortcut s n := large w s le
    rw [p.1] at b
    unfold Q at b
    omega
  refine ⟨s,d,a+3,longer,fun c => ?_⟩
  obtain ⟨n,_,w,res,p⟩ := all c
  obtain ⟨b,fst,e⟩ := h.forces w (by omega)
    (fun k lk => le_trans (by unfold Q; omega) (large w k lk))
  exact ⟨n,res,(show n/3^(a+3)=word i from fst.first).trans l.symm,⟨i,j,a+3,b,l.symm,r.symm,fst,e⟩,
    fun k lk => lt_of_lt_of_le (by unfold Q; omega) (large w k lk),p⟩

theorem listed_iff : f ∈ entries ↔ ∃ x, Uses f x := by
  constructor
  · intro mem
    obtain ⟨_,_,_,_,g⟩ := realize mem (by decide : 0 < 1) (by decide : ¬3 ∣ 1) 0
    obtain ⟨x,_,_,p,_⟩ := g 0
    exact ⟨x,p⟩
  · rintro ⟨_,p⟩
    exact p.listed

end
end Transitions
end ConjectureLab.Collatz
