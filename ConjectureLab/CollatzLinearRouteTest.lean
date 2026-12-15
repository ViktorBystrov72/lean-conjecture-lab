module

public import ConjectureLab.CollatzLinearRouteEvery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite test of missed visits in a chosen dyadic interval
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
variable {X Z C B : ℕ}

def missed (n X B r : ℕ) :=
  (Ioo X (2*X)).filter fun x =>
    x+2^n ≤ 2*X ∧ x%2^n=r ∧ Route.scan n B 2 x

theorem missed_empty (h : CollatzConjecture) (X : ℕ) :
    ∃ B, ∀ n r, missed n X B r = ∅ := by
  obtain ⟨B,g⟩ := Census.common_deadline h (2*X)
  refine ⟨B,fun n r => eq_empty_of_forall_notMem fun x hx => ?_⟩
  obtain ⟨a,_,_,f⟩ := mem_filter.mp hx
  obtain ⟨p,q⟩ := mem_Ioo.mp a
  obtain ⟨t,u,v⟩ := g x (by omega) q.le
  have e := scan_iff.mp f 0 (Nat.two_pow_pos _) t u
  rw [add_zero,v.1] at e
  omega

theorem missed_large (q : Frequent Z C) (p : 1 < Z) (f : Floor Z Z)
    (a : 1 ≤ n) (w : 2^(C*n) ≤ X) (r₀ : r < 2^n) (B : ℕ) :
    X < (missed n X B r).card^71 := by
  obtain ⟨_,_,_,h⟩ := q n X a w
  obtain ⟨S,c,_,u⟩ := h r r₀
  apply c.trans_le
  apply Nat.pow_le_pow_left
  apply card_le_card
  intro x hx
  obtain ⟨l,g⟩ := u x hx
  have b := Nat.two_pow_pos n
  obtain ⟨d,e,_⟩ := g 0 b
  have k := (g (2^n-1) (by omega)).2.1
  refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,by omega⟩,by omega,l,scan_iff.mpr ?_⟩
  intro i hi j _
  have t := (g i hi).2.2
  exact (show 2 ≤ Z from p).trans (f.extend t.2.1 t.2.2 j)

theorem criterion :
    CollatzConjecture ↔ ∀ C : ℕ, 1 ≤ C → ∃ n X B r : ℕ,
      1 ≤ n ∧ 2^(C*n) ≤ X ∧ r < 2^n ∧ (missed n X B r).card^71 ≤ X := by
  constructor
  · intro h C _
    obtain ⟨B,g⟩ := missed_empty h (2^C)
    exact ⟨1,2^C,B,0,by decide,by simp,by decide,by simp [g]⟩
  intro g
  by_contra h
  obtain ⟨Z,p,u,f⟩ := floor_exists h
  obtain ⟨C,c,q⟩ := every u
  obtain ⟨n,X,B,r,a,w,r₀,v⟩ := g C c
  exact (missed_large q p f a w r₀ B).not_ge v

end
end ConjectureLab.Collatz.LinearRoute
