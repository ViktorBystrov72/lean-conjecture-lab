module

public import ConjectureLab.CollatzRouteSpacing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing the complete sample with bounded gaps and a prescribed clock
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

variable {s d r u R : ℕ}

theorem ordered (ne : w ≠ []) (m : r ≤ 1) (l : s+160 ≤ R) (q : R ≤ 216) :
    ∀ x ∈ (ensemble w).points,
      Spaced s (rise w+r+R) (3*w.length+1) (offset w r ((ensemble w).value x)) := by
  induction w generalizing s R with
  | nil => contradiction
  | cons a w ih =>
    rw [ensemble]
    intro x hx
    obtain ⟨g,h⟩ := mem_product.mp hx
    obtain ⟨i,j,k,li,lj,lk,e⟩ := triple_choices x.2 h
    have p : Spaced 2 (rise (a::w)+r+2*i) (3*w.length+1)
        (offset w r ((ensemble w).value x.1)) := by
      by_cases f : w = []
      · subst w
        have lo := rise_min a []
        have hi := rise_balance (w := [a]) (by simp)
        rw [width,width] at hi
        have := span_hi a
        rw [offset,List.length_nil]
        change Spaced 2 _ 1 (3^0+2^r*0)
        rw [pow_zero,mul_zero,add_zero]
        exact Spaced.start (by omega) (by omega)
      have t := span_lo a
      have b := span_hi a
      have z := ih (s := 2) (R := span a+2*i) f (by omega) (by omega) x.1 g
      rw [rise_step f,show rise w+span a+r+2*i=rise w+r+(span a+2*i) by omega]
      exact z
    change Spaced s _ _ (offset (a::w) r
      (3^3*(ensemble w).value x.1+2^rise (a::w)*triple.value x.2))
    rw [offset_step,e,List.length_cons,show 3*(w.length+1)+1=3*w.length+1+3 by omega]
    exact p.packet li lj lk l q

theorem fixed_clock (ne : w ≠ []) (m : r ≤ 1) (x : (ensemble w).Index)
    (h : x ∈ (ensemble w).points) :
    Spaced 3 (width w+4) (3*w.length+1) (offset w r ((ensemble w).value x)) := by
  have q := ordered (s := 3) (R := 164-r) ne m (by omega) (by omega) x h
  rw [show rise w+r+(164-r) = width w+4 by have := arrival_time ne; omega] at q
  exact q

def Covers (a d t : ℕ) : Prop :=
  ∀ y, ¬3 ∣ y → ∃ u, Spaced 3 t d u ∧ u ≡ y [MOD 3^(a+d)]

theorem Covers.ordinary {a : ℕ} (g : Covers a d t) : Positions.Cover a d t := by
  intro y hy
  obtain ⟨u,q,e⟩ := g y hy
  exact ⟨u,q.pattern (by decide),e⟩

end
end ConjectureLab.Collatz.Route
