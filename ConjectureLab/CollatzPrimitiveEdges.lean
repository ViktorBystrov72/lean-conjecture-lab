module

public import ConjectureLab.CollatzSavingTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The map on primitive classes is a permutation

Each primitive class has exactly one successor and predecessor.
An edge between them carries a well-defined label in {1,2,3,4}.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n x y z v k e f d : ℕ}

/-- Move by F and remove every available factor of two. -/
structure Edge (x e y : ℕ) : Prop where
  src : Primitive x
  dst : Primitive y
  eq : Same (grow x) (2^e*y)

theorem Primitive.zero (a : Primitive x) : Rank x 0 := ⟨saves_zero _,a⟩

theorem rank_same (c : Same x y) (a : Rank x k) : Rank y k :=
  ⟨(same_saves c).mp a.1,mt (same_saves c).mpr a.2⟩

theorem Edge.rank (a : Edge x e y) : Rank (grow x) e := a.dst.rank a.eq

theorem Edge.bounds (a : Edge x e y) : 1 ≤ e ∧ e ≤ 4 := by
  obtain ⟨i,lo,hi,h⟩ := a.src.zero.step a.src.pos
  rw [zero_add] at h
  rw [rank_unique a.rank h]
  exact ⟨lo,hi⟩

theorem successor (a : Primitive x) : ∃ e y, Edge x e y := by
  obtain ⟨i,_,_,h⟩ := a.zero.step a.pos
  rw [zero_add] at h
  obtain ⟨y,b,c⟩ := h.core
  exact ⟨_,_,a,b,c⟩

theorem Edge.forward (a : Edge x e y) (b : Edge z f v) (c : Same x z) :
    e = f ∧ Same y v := by
  have h : Same (grow x) (grow z) := c.iterate 1
  have eq := rank_unique (rank_same h a.rank) b.rank
  refine ⟨eq,?_⟩
  have p := a.eq.symm.trans (h.trans b.eq)
  rw [eq,same_scale] at p
  exact p

theorem Edge.backward (a : Edge x e y) (b : Edge z f v) (c : Same y v) :
    e = f ∧ Same x z := by
  have t : Same (2^f*x) (2^e*z) := by
    apply (same_iterate 1 _ _).mp
    rw [grow_scale,grow_scale]
    have p := a.eq.scale f
    have q := b.eq.scale e
    rw [← mul_assoc,← pow_add,add_comm] at p
    rw [← mul_assoc,← pow_add] at q
    exact p.trans ((c.scale _).trans q.symm)
  have eq := rank_unique (rank_same t (rank_scale a.src.zero f)) (rank_scale b.src.zero e)
  rw [add_zero,add_zero] at eq
  rw [eq,same_scale] at t
  exact ⟨eq.symm,t⟩

/-- Undo F on the classes. The two extra binary places ensure a
unit representative even if the supplied integer is divisible by three. -/
theorem predecessor (a : Primitive x) : ∃ e y, Edge y e x := by
  obtain ⟨w,u,b⟩ := unit_lift a.pos
  obtain ⟨v,p⟩ := worst_covers 1 w u
  have eq : grow v = 2^2*w := by
    rw [worst_one] at p
    exact image_of_path p
  have h : Same (grow v) (2^4*x) := by
    have t := b.symm.scale 2
    rw [← mul_assoc,← pow_add] at t
    rw [eq]
    exact t
  have pv : 0 < v := by
    by_contra! l
    have g := h.symm.pos (Nat.mul_pos (Nat.two_pow_pos _) a.pos)
    rw [show v = 0 by omega] at g
    simp [grow] at g
  have hi : Rank (grow v) 4 := a.rank h
  obtain ⟨k,l⟩ := rank_exists (mt (full_iterate pv 1).mpr hi.not_full)
  obtain ⟨y,q,g⟩ := l.core
  have next := g.iterate 1
  rw [grow_scale] at next
  have le := (l.interval (d := 1) hi pv).1
  refine ⟨4-k,y,q,a,(same_scale k _ _).mp ?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : k ≤ 4)]
  exact next.symm.trans h

theorem Edge.append {i : ℕ} (a : Edge x e y)
    (p : Same (orbit grow i n) (2^k*x)) :
    Same (orbit grow (i+1) n) (2^(k+e)*y) := by
  have h := p.iterate 1
  rw [grow_scale,← grow_add] at h
  rw [pow_add,mul_assoc]
  exact h.trans (a.eq.scale k)

end
end Savings
end ConjectureLab.Collatz
