module

public import ConjectureLab.CollatzPartnerRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The primitive representative at each odd depth

On an escaping component, remove all available powers of two from
each iterate of F modulo eventual equality. The result is unique up
to that same equality, and different depths give different classes.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n d j k h t x y : ℕ}

/-- A primitive representative of the class at odd depth d.
The exponent k includes all halvings up to that depth. -/
structure Core (n d k x : ℕ) : Prop where
  prim : Primitive x
  eq : Same (orbit grow d n) (2^k*x)

theorem Core.rank (a : Core n d k x) : Rank (orbit grow d n) k := a.prim.rank a.eq

theorem core_exists (pn : 0 < n) (inj : InjectiveOrbit n) (d : ℕ) :
    ∃ k x, Core n d k x := by
  obtain ⟨i,a⟩ := escape_rank pn inj
  obtain ⟨e,_,_,b⟩ := a.forward pn d
  obtain ⟨x,p,c⟩ := b.core
  exact ⟨_,_,p,c⟩

theorem Core.unique (a : Core n d k x) (b : Core n d h y) : k = h ∧ Same x y := by
  have e := rank_unique a.rank b.rank
  subst h
  exact ⟨rfl,(same_scale _ _ _).mp (a.eq.symm.trans b.eq)⟩

theorem Core.separate (pn : 0 < n) (inj : InjectiveOrbit n)
    (a : Core n d k x) (b : Core n j h y) (e : Same x y) : d = j := by
  rcases le_total d j with l | l
  · exact separation pn inj a.rank a.eq (b.eq.trans (e.symm.scale _)) b.rank l
  · exact (separation pn inj b.rank b.eq (a.eq.trans (e.scale _)) a.rank l).symm

theorem Core.interval (pn : 0 < n) (a : Core n d k x) (b : Core n (d+j) h y) :
    k+j ≤ h ∧ h ≤ k+worst j+2 := by
  have q := b.rank
  rw [grow_add] at q
  exact a.rank.interval q (positive pn d)

theorem Core.next (a : Core n d k x) (b : Core n (d+1) h y) :
    ∃ e, k+e = h ∧ Edge x e y := by
  obtain ⟨e,z,c⟩ := successor a.prim
  have g : Core n (d+1) (k+e) z := ⟨c.dst,c.append a.eq⟩
  obtain ⟨p,q⟩ := g.unique b
  exact ⟨_,p,a.prim,b.prim,c.eq.trans (q.scale _)⟩

theorem Core.read (a : Core n (oddSteps t n) k x) :
    ∃ i, k = t+i ∧ Same (orbit shortcut t n) (2^i*x) := by
  have b := a.rank
  rw [restore] at b
  have le : t ≤ k := b.bound (saves_iff.mpr ⟨_,Same.refl _⟩)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  have e := a.eq
  rw [restore,pow_add,mul_assoc,same_scale] at e
  exact ⟨_,rfl,e⟩

theorem Core.ahead (pn : 0 < n) (a : Core n d k x) : Ahead n k x := by
  obtain ⟨t,rfl⟩ := (show ∃ t, d = oddSteps t n by
    obtain ⟨t,r⟩ := odd_clock pn d
    exact ⟨t,r.symm⟩)
  obtain ⟨i,rfl,c⟩ := a.read
  exact c.ahead pn

theorem Core.injective (pn : 0 < n) (inj : InjectiveOrbit n) (a : Core n d k x) :
    InjectiveOrbit x := (a.ahead pn).injective inj

theorem Core.depth (pn : 0 < n) (a : Core n d k x) : d ≤ k := by
  obtain ⟨t,h⟩ := odd_clock pn d
  subst d
  obtain ⟨i,rfl,_⟩ := a.read
  exact (oddSteps_le t n).trans (Nat.le_add_right _ _)

theorem high_cores (pn : 0 < n) (inj : InjectiveOrbit n) (B : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ k x, Core n d k x → ∀ t, B ≤ orbit shortcut t x := by
  obtain ⟨T,h⟩ := late_floor inj B
  exact ⟨T,fun _ l _ _ a => h _ (l.trans (a.depth pn)) _ (a.ahead pn)⟩

end
end Savings
end ConjectureLab.Collatz
