module

public import ConjectureLab.CollatzRouteBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A full tree of first arrivals with savings in the shortcut clock
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

open Partners

def family (z k B m : ℕ) : Prop :=
  ∃ S : Finset ℕ, 2^(m*(B/165+2)) ≤ S.card ∧
    ∀ x ∈ S, ¬3 ∣ x ∧ 2^reserve k*z ≤ x ∧ Higher (k*m+reserve k) (B*m) x z

theorem Block.tree (b : Block B k) (p : ¬3 ∣ z) (m : ℕ) : family z k B m := by
  induction m with
  | zero =>
    let x := 2^reserve k*z
    have a : Higher (reserve k) 0 x z :=
      ⟨halves _ _,fun _ l => Fusion.down_to (by omega) l⟩
    refine ⟨{x},by simp,?_⟩
    intro y hy
    obtain rfl := mem_singleton.mp hy
    simpa only [mul_zero,zero_add] using And.intro (Frontier.scale_unit p (reserve k))
      (And.intro (le_refl x) a)
  | succ m ih =>
    obtain ⟨S,c,q⟩ := ih
    choose! f size paths using fun x (hx : x ∈ S) => b.many x (q x hx).1
    have g : (S : Set ℕ).PairwiseDisjoint f := by
      intro x hx y hy ne
      exact disjoint_left.mpr fun v a l => ne
        ((paths x hx v a).2.1.symm.trans (paths y hy v l).2.1)
    refine ⟨S.biUnion f,?_,?_⟩
    · rw [card_biUnion g,add_mul,one_mul,pow_add]
      apply (Nat.mul_le_mul_right _ c).trans
      simpa only [sum_const,smul_eq_mul] using
        sum_le_sum (s := S) (f := fun _ => 2^(B/165+2)) size
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
    obtain ⟨_,l,h⟩ := q x hx
    obtain ⟨u,e⟩ := paths x hx y hy
    obtain ⟨r,a⟩ := b.above (by omega) l e
    refine ⟨u,l.trans r,?_⟩
    rw [mul_add,mul_one,mul_add B m,mul_one,
      show k*m+k+reserve k = k+(k*m+reserve k) by omega,add_comm (B*m)]
    exact h.prepend e a

end
end ConjectureLab.Collatz.Route
