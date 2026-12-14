module

public import ConjectureLab.CollatzFamilyHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzUnscaledTest

/-!
# Wide witnesses with prescribed binary digits

The single wide-witness test is unchanged if both ends of the
witness are fixed in advance. When the input reaches one, bounded
gaps suffice for simultaneous occurrences in the same interval.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {n d s y r b q k X j t m c : ℕ}

theorem Family.later (f : Family n d k X r q b) (l : d ≤ s) :
    Family n s k X r q b := by
  intro c hc u
  obtain ⟨S,e,h⟩ := f _ hc u
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨_,e,fun y hy => ?_⟩
  obtain ⟨g,v⟩ := h y hy
  exact ⟨by rw [grow_add,grow_add _ _ n,g],v⟩

/-- A common search window supplies all the tables at once. The
starting threshold A is independent of the choice of the tables. -/
theorem wide_windows (m : ℕ) :
    ∃ J : ℕ, ∀ n : ℕ, 0 < n → ReachesOne step n → ∃ A : ℕ,
      ∀ s ≥ A, ∃ u i, s ≤ u ∧ u ≤ s+J ∧
        ∀ {k r q b j t : ℕ}, A+210*k ≤ 4*s → 0 < j → Cover q j t →
          r+t+4*q+6*b ≤ k → ∃ X, Family n (4*u) k X r q b ∧
            ∀ y, y/2^k=X → y/2^i=m ∧ 2^u*n ≤ y := by
  obtain ⟨J,g⟩ := head_windows m
  refine ⟨J,fun n pn a => ?_⟩
  obtain ⟨A,h⟩ := g n pn a
  refine ⟨A,fun s l => ?_⟩
  obtain ⟨e,i,lo,hi,p⟩ := h (4*s) (by omega)
  refine ⟨(e+3)/4,i,by omega,by omega,?_⟩
  intro k r q b j t dl hj v room
  obtain ⟨X,f,top⟩ := p dl hj v room
  exact ⟨_,f.later (by omega),top⟩

/-- At any fixed ends, the set of admissible clocks s is empty
or intersects every sufficiently late window of length J+1. -/
theorem wide_ends (m : ℕ) (hc : c < 2^r) (pn : 0 < n) :
    ReachesOne step n ↔ ∃ s y i : ℕ, 0 < s ∧ Routing.Wide s n y ∧
      y%2^r=c ∧ y/2^i=m := by
  constructor
  · intro a
    obtain ⟨_,g⟩ := wide_windows m
    obtain ⟨A,h⟩ := g n pn a
    let k := r+period r+4*r+6*0
    obtain ⟨s,i,l,_,p⟩ := h (A+210*k+1) (by omega)
    obtain ⟨X,f,top⟩ := p (by omega : A+210*k ≤ 4*(A+210*k+1))
      (by decide : 0 < 1) ((one_iff r _).mpr le_rfl) (le_refl k)
    obtain ⟨S,e,F⟩ := f c hc (oddSteps_le _ _)
    obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos 0)
    obtain ⟨eq,b,low⟩ := F y hy
    obtain ⟨u,v⟩ := top y b
    exact ⟨_,_,_,by omega,⟨eq.symm,v⟩,low,u⟩
  · rintro ⟨s,y,_,p,w,_⟩
    exact w.reaches pn p

end
end Positions
end ConjectureLab.Collatz
