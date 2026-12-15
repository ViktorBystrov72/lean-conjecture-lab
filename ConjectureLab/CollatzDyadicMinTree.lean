module

public import ConjectureLab.CollatzDyadicMinParent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The children of a class are indexed by its allowed gaps
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

def Child (d v k w : ℕ) : Prop :=
  ∃ t x z y, Extension d t x z k y ∧ z % 3^d = v ∧ y % 3^(d+1) = w

theorem Child.unit (c : Child d v k w) : w ∈ units (d+1) := by
  obtain ⟨_,_,_,_,a,_,rfl⟩ := c
  apply unit_residue (Nat.succ_pos d)
  rw [← a.opt.path.1]
  exact unit_target (by rw [a.opt.path.2]; omega)

theorem Child.law (c : Child d v k w) :
    3*v+1 ≡ 2^k*w [MOD 3^(d+1)] := by
  obtain ⟨_,_,z,y,a,rfl,rfl⟩ := c
  have p : 3*(z%3^d)+1 ≡ 3*z+1 [MOD 3^(d+1)] := by
    rw [pow_succ']
    exact ((Nat.mod_modEq _ _).mul_left' _).add_right _
  rw [a.step] at p
  exact p.trans ((Nat.mod_modEq _ _).symm.mul_left _)

theorem Child.time (c : Child d v k w) (h : 0 < d) : clock (d+1) w = clock d v + k := by
  obtain ⟨_,_,_,_,a,rfl,rfl⟩ := c
  rw [clock_eq (Nat.succ_pos d) a.opt,clock_eq h a.prefixOpt]

theorem Child.unique (c : Child d v k w) (b : Child d v k u) : w = u := by
  have e := Nat.ModEq.cancel_left_of_coprime (Routing.pow32 (d+1) k) (c.law.symm.trans b.law)
  change w%3^(d+1) = u%3^(d+1) at e
  rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp c.unit).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp b.unit).1)] at e

theorem Child.parent (a : Child d v k w) (b : Child d u i w) : v = u ∧ k = i := by
  obtain ⟨_,_,_,_,p,rfl,e⟩ := a
  obtain ⟨_,_,_,_,q,rfl,f⟩ := b
  exact parent_eq p q (e.trans f.symm)

theorem onto (h : 0 < d) (a : w ∈ units (d+1)) :
    ∃ v ∈ units d, ∃ k ∈ gaps d v, Child d v k w := by
  obtain ⟨t,z,k,b,_⟩ := split_optimal (code (Nat.succ_pos d) a) (anchor_odd _ _)
  have u := b.prefixRead.unit (by have := b.opt.odd; omega) h
  exact ⟨_,unit_residue h u,k,mem_gaps.mpr ⟨_,_,_,_,b,rfl⟩,
    _,_,_,_,b,rfl,anchor_mod (mem_range.mp (mem_filter.mp a).1)⟩

theorem child_exists (d v k : ℕ) : ∃ w, k ∈ gaps d v → Child d v k w := by
  by_cases p : k ∈ gaps d v
  · obtain ⟨_,_,_,_,a,b⟩ := mem_gaps.mp p
    exact ⟨_,fun _ => ⟨_,_,_,_,a,b,rfl⟩⟩
  exact ⟨0,fun a => (p a).elim⟩

def child (d v k : ℕ) := (child_exists d v k).choose

theorem edge (u : k ∈ gaps d v) : Child d v k (child d v k) :=
  (child_exists d v k).choose_spec u

end
end ConjectureLab.Collatz.DyadicMin
