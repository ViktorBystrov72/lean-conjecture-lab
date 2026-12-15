module

public import ConjectureLab.CollatzIncrementSegmentSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single budget for first exits, first visits and cycle lengths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- Either the elementary count or the interval estimate suffices. -/
def Budget (B D : ℕ) := B ≤ D ∨ 15^20*B^19 ≤ D^20

theorem Budget.enough (b : Budget B D) (p : 0 < x)
    (a : Set.InjOn (fun j => orbit shortcut j x) ↑(range t))
    (h : ∀ j < t, orbit shortcut j x ≤ B) : t ≤ D := by
  rcases Nat.eq_zero_or_pos t with rfl|l
  · omega
  have q : 0 < B := (shortcut_positive p 0).trans_le (h 0 l)
  rcases b with g|g
  · have sub : vertices x t ⊆ Icc 1 B := by
      intro y v
      obtain ⟨i,r,rfl⟩ := mem_image.mp v
      exact mem_Icc.mpr ⟨shortcut_positive p i,h i (mem_range.mp r)⟩
    have f := card_le_card sub
    rw [vertices,card_image_of_injOn a,card_range,Nat.card_Icc] at f
    omega
  apply (Nat.pow_le_pow_iff_left (n:=20) (by decide)).mp
  exact (segment_power (m:=1) q a (fun j e => ⟨shortcut_positive p j,
    by have := h j e; omega⟩)).trans g

theorem first_injective (g : InverseMass.First y t x) :
    Set.InjOn (fun i => orbit shortcut i x) ↑(range t) := by
  intro i hi j hj e
  have r := mem_range.mp hi
  have s := mem_range.mp hj
  have a := g.shift r.le
  change orbit shortcut i x = orbit shortcut j x at e
  rw [e] at a
  have := a.time (g.shift s.le)
  omega

theorem Budget.exit (b : Budget B D) (h : Flux.Crossing B x t) : t ≤ D :=
  b.enough h.pos (first_injective h.earlier) h.low

theorem Budget.visit (b : Budget B D) (p : 0 < x) (r : ReachesOne step x)
    (h : ∀ j, orbit shortcut j x ≤ B) : ∃ t ≤ D, orbit shortcut t x = 1 := by
  obtain ⟨t,q⟩ := Peaks.first_exists ((reachesOne_iff_shortcut x).mp r)
  exact ⟨t,b.enough p (first_injective q) (fun j _ => h j),q.1⟩

theorem Budget.period (b : Budget B D) (c : Top n q N) (l : N ≤ B) : q ≤ D :=
  b.enough c.lap.pos c.lap.simple (fun j _ => (c.bound _ (c.lap.visit j)).trans l)

theorem Top.returns (c : Top n p N) : orbit shortcut p N = N := by
  obtain ⟨i,_,e⟩ := mem_image.mp c.at_top
  rw [← e]
  exact returns_after c.lap.loop _

end
end ConjectureLab.Collatz.Increments
