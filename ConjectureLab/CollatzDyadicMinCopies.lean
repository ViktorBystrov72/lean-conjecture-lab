module

public import ConjectureLab.CollatzDyadicMinExit
public import ConjectureLab.CollatzQueryCopies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any prescribed first-loss class contains a copy of the entire first-visit problem
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

/-- Survival up to d in a specified class followed by an immediate drop. -/
def OutAt (d v x : ℕ) : Prop := (∃ i, x = term d v i) ∧ Drop (d+1) x

theorem out_copy (h : 0 < d) (u : v ∈ units d) :
    ∃ t j : ℕ, ∃ f : ℕ → ℕ, 2 ≤ t ∧ 0 < j ∧ Census.Copies 0 (2^(4*(d+1)+1)) (f 1) t j f ∧
      ∀ x, 0 < x → OutAt d v (f x) ∧ Census.Translation x (f x) t j := by
  obtain ⟨r,a⟩ := first_loss h u
  obtain ⟨t,j,f,p,q,c⟩ := Census.copies (Nat.two_pow_pos (4*(d+1)+1)) r 0
  refine ⟨t,j,f,p,q,?_,fun x b => ⟨a _ (c.residue b),c.copy b 0 le_rfl⟩⟩
  exact ⟨fun {_} b => (c.residue b).trans (c.residue (by decide : 0 < 1)).symm,
    c.lower,c.upper,c.apart,c.copy⟩

theorem out_iff (h : 0 < d) (u : v ∈ units d) :
    CollatzConjecture ↔ ∀ x, OutAt d v x → ReachesOne step x := by
  constructor
  · rintro c x ⟨⟨i,rfl⟩,_⟩
    exact c _ (by have := (term_nodrop h u i).1; omega)
  intro g x p
  obtain ⟨_,_,f,_,_,_,a⟩ := out_copy h u
  exact (a x p).2.reaches.mpr (g (f x) (a x p).1)

theorem delayed (h : 0 < d) (u : v ∈ units d) (m : ℕ) :
    ∃ x, m < x ∧ ReachesOne step x ∧ OutAt d v x ∧
      ∀ i ≤ d, ¬Drop i x := by
  obtain ⟨_,_,f,_,_,c,a⟩ := out_copy h u
  have p := Nat.two_pow_pos (m+1)
  obtain ⟨o,b⟩ := a _ p
  have q : ReachesOne step (2^(m+1)) :=
    (reaches_iff_grow p).mpr ⟨0,m+1,rfl⟩
  refine ⟨_,(Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))).trans_le
    (c.lower p),b.reaches.mp q,o,?_⟩
  intro i l g
  have z := g.later (p.trans_le (c.lower p)) l
  obtain ⟨j,e⟩ := o.1
  exact (term_nodrop h u j).2 (e ▸ z)

end
end ConjectureLab.Collatz.DyadicMin
