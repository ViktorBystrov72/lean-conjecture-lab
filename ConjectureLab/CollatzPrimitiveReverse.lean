module

public import ConjectureLab.CollatzPrimitiveWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Backward primitive classes and a two-sided constraint

If an orbit escapes, the primitive classes run indefinitely in both
directions. On one side the powers of two divided by powers of three
are summable, and on the other side the reciprocals are summable.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n i j d h k e x y z : ℕ} {a b : ℕ → ℕ}

theorem Core.prepend (c : Core x d k z) (p : Edge y e x) :
    Core y (d+1) (e+k) z := by
  have h := p.eq.iterate d
  rw [grow_scale] at h
  refine ⟨c.prim,?_⟩
  rw [orbit,pow_add,mul_assoc]
  exact h.trans (c.eq.scale e)

theorem backwards (p : Primitive n) (d : ℕ) :
    ∃ x k, Primitive x ∧ Core x d k n := by
  induction d with
  | zero => exact ⟨n,0,p,p,by simp only [pow_zero,one_mul,orbit]; exact Same.refl _⟩
  | succ d ih =>
    obtain ⟨x,k,q,c⟩ := ih
    obtain ⟨e,y,u⟩ := predecessor q
    exact ⟨_,_,u.src,c.prepend u⟩

theorem Core.reverse_weight (px : 0 < x) (c : Core x d k n) :
    survival x = (3:ℝ)^d/2^k * survival n := by
  rw [c.weight px]
  field_simp

theorem Core.reverse_injective (px : 0 < x) (c : Core x d k n)
    (inj : InjectiveOrbit n) : InjectiveOrbit x := by
  apply (survival_positive_iff px).mp
  rw [c.reverse_weight px]
  have := (survival_positive_iff c.prim.pos).mpr inj
  positivity

theorem Core.span (p : Primitive x) (c : Core x d k n) :
    d ≤ k ∧ k ≤ worst d+2 := by
  simpa using p.zero.interval c.rank p.pos

theorem Core.change (c : Core x d k n) (a : Same y x) : Core y d k n :=
  ⟨c.prim,(a.iterate d).trans c.eq⟩

theorem separated_reverse (inj : InjectiveOrbit n)
    (c : ∀ j, Primitive (a j) ∧ Core (a j) j (b j) n) : Separated a := by
  intro i j h
  obtain ⟨p,f⟩ := c i
  exact f.separate p.pos (f.reverse_injective p.pos inj)
    ((c j).2.change h) (Same.refl n)

theorem reverse_sum (pn : 0 < n) (inj : InjectiveOrbit n)
    (c : ∀ j, Primitive (a j) ∧ Core (a j) j (b j) n) :
    Summable (fun j => (3:ℝ)^j/2^(b j)) := by
  have pos := (survival_positive_iff pn).mpr inj
  have h := (separated_reverse inj c).weights (fun j => (c j).1.pos)
  apply (h.mul_right (survival n)⁻¹).congr
  intro j
  obtain ⟨p,f⟩ := c j
  rw [f.reverse_weight p.pos,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]

/-- At every primitive point on an escaping component the two
sequences exist simultaneously. At higher odd depths their cumulative
binary exponents must lie on opposite sides of the critical slope. -/
theorem both_sides (p : Primitive n) (inj : InjectiveOrbit n) :
    ∃ a b f g : ℕ → ℕ,
      (∀ j, Core n j (f j) (a j)) ∧
      (∀ j, Primitive (b j) ∧ Core (b j) j (g j) n) ∧
      Summable (fun j => (2:ℝ)^(f j)/3^j) ∧
      Summable (fun j => (3:ℝ)^j/2^(g j)) := by
  choose f a h using core_exists p.pos inj
  choose b g c using backwards p
  exact ⟨a,b,f,g,h,c,forward_sum p.pos inj h,reverse_sum p.pos inj c⟩

end
end Savings
end ConjectureLab.Collatz
