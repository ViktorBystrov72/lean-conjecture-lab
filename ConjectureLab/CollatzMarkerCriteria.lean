module

public import ConjectureLab.CollatzMarkerSplice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A pointwise escape test with a single changed suffix

On an escaping orbit every sufficiently late record forces a return.
Conversely, arbitrarily long record returns based on one fixed orbit
already imply escape from that start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {n p u x k l y B q v : ℕ}

theorem Return.count (a : Return p u x k l y) : u ≤ k := by
  rw [← a.segment.2]
  exact oddSteps_le _ _

theorem Last.above (h : Last p u x) (near : Near (3*B+1) p u) (i : ℕ) :
    B < orbit shortcut i x := by
  have later (j : ℕ) (pos : 0 < j) : 3*B+1 < orbit shortcut j x :=
    lt_of_not_ge fun le => h.after j pos ((near.smaller le).initial
      (shortcut_positive (show 0 < x by have := h.odd; omega) j))
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · have big : 3*B+1 < shortcut x := later 1 (by decide)
    rw [shortcut,h.odd,ite_eq_right (by decide : ¬(1:ℕ)=0)] at big
    change B < x
    omega
  · have := later i pos
    omega

theorem Record.later (r : Record p u) (lt : q < p) (near : Near n q v) : Near n p u := by
  refine ⟨r.gap,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^v by positivity)
  have a := Nat.mul_le_mul_left (3*n) (r.best q lt v near.1).le
  have b := Nat.mul_le_mul_right (3^u) near.2
  nlinarith only [a,b]

theorem records_unbounded (B : ℕ) : ∃ p u, B < p ∧ Record p u := by
  obtain ⟨p,u,r,h⟩ := record_near (3^B)
  have d : B < u := h.deep le_rfl
  have lo := r.gap
  have lt : u < p := by
    by_contra! le
    exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide) le).trans
      (Nat.pow_le_pow_left (by decide) u)) lo
  exact ⟨p,u,by omega,r⟩

theorem all_records (pn : 0 < n) (inj : InjectiveOrbit n) (B : ℕ) :
    ∃ Q, ∀ p u, Q < p → Record p u →
      ∃ i k l y, Last p u (orbit shortcut i n) ∧ Return p u (orbit shortcut i n) k l y ∧
        ∀ j ≤ p, B < track (orbit shortcut i n) k j := by
  obtain ⟨q,v,base⟩ := near_exists (n+(3*B+1))
  refine ⟨q,fun p u lt r => ?_⟩
  have near := r.later lt base
  obtain ⟨i,k,l,y,last,ret⟩ := forced inj pn (near.smaller (Nat.le_add_right _ _))
  exact ⟨i,k,l,y,last,ret,fun _ hi => ret.large
    (last.above (near.smaller (Nat.le_add_left _ _))) _ hi⟩

theorem escape_iff (pn : 0 < n) :
    InjectiveOrbit n ↔ ∀ B, ∃ p u i k l y, B < p ∧ Record p u ∧
      Return p u (orbit shortcut i n) k l y := by
  constructor
  · intro inj B
    obtain ⟨Q,all⟩ := all_records pn inj 0
    obtain ⟨p,u,lt,r⟩ := records_unbounded (B+Q)
    obtain ⟨i,k,l,y,_,a,_⟩ := all p u (by omega) r
    exact ⟨p,u,i,k,l,y,by omega,r,a⟩
  · intro some
    by_contra rep
    obtain ⟨B,bound⟩ := bounded_of_repeat rep
    obtain ⟨p,u,i,k,l,y,lt,r,a⟩ := some (B+1)
    exact not_lt_of_ge (a.lap.bounded r (fun j _ => track_bound bound i k j)) lt

theorem all_iff (pn : 0 < n) :
    InjectiveOrbit n ↔ ∀ p u, Record p u → Near n p u →
      ∃ i k l y, Return p u (orbit shortcut i n) k l y := by
  constructor
  · intro inj p u _ near
    obtain ⟨i,k,l,y,_,a⟩ := forced inj pn near
    exact ⟨i,k,l,y,a⟩
  · intro all
    apply (escape_iff pn).2
    intro B
    obtain ⟨q,v,base⟩ := near_exists n
    obtain ⟨p,u,lt,r⟩ := records_unbounded (B+q)
    obtain ⟨i,k,l,y,a⟩ := all p u r (r.later (by omega) base)
    exact ⟨p,u,i,k,l,y,by omega,r,a⟩


end
end Markers
end ConjectureLab.Collatz
