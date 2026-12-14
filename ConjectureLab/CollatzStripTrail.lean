module

public import ConjectureLab.CollatzStripQuarters
public import ConjectureLab.CollatzCountDelay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The first exit of a fractional return

A path inside the strip cannot be infinite. The numerator decreases on
every halving and never increases on an odd step. At an odd input the
binary valuation of the input plus one decreases strictly.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

structure Trail (p u x t z : ℕ) : Prop where
  endpt : path x t = z
  inside : ∀ i ≤ t, Strip p u (path x i)

structure Sink (p u z : ℕ) : Prop where
  member : Strip p u z
  stop : ¬ Strip p u (shortcut z)

theorem Strip.refl (h : Strip p u x) : Trail p u x 0 x :=
  ⟨rfl,fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact h⟩

theorem Trail.first (h : Trail p u x t z) : Strip p u x := h.inside 0 (by omega)

theorem Trail.last (h : Trail p u x t z) : Strip p u z :=
  h.endpt ▸ h.inside t le_rfl

theorem Trail.prepend (h : Trail p u (shortcut x) t z) (a : Strip p u x) :
    Trail p u x (t+1) z := by
  refine ⟨h.endpt,?_⟩
  rintro (_|i) hi
  · exact a
  · exact h.inside i (by omega)

theorem Trail.tail (h : Trail p u x (t+1) z) : Trail p u (shortcut x) t z :=
  ⟨h.endpt,fun i hi => h.inside (i+1) (by omega)⟩

theorem Trail.max_time (h : Trail p u x t z) (a : Sink p u z)
    (g : Trail p u x k y) : k ≤ t := by
  by_contra! lt
  have e := g.inside (t+1) lt
  rw [path,shortcut_orbit_add] at e
  apply a.stop
  rw [← h.endpt]
  exact e

theorem Trail.unique (h : Trail p u x t z) (a : Sink p u z)
    (g : Trail p u x k y) (b : Sink p u y) : t = k ∧ z = y := by
  have e := le_antisymm (g.max_time b h) (h.max_time a g)
  subst k
  exact ⟨rfl,h.endpt.symm.trans g.endpt⟩

theorem even_eq (o : x%2=0) : x = 2*shortcut x := by
  rw [shortcut,ite_eq_left o]
  omega

theorem Strip.next_even (h : Strip p u x) (o : x%2=0) :
    Strip p u (shortcut x) ∧ excess p u (shortcut x) < excess p u x := by
  have e := even_eq o
  have a : Strip p u (2*shortcut x) := e ▸ h
  have b := a.half
  have d : excess p u x = 2 * excess p u (shortcut x) := by
    calc
      _ = excess p u (2*shortcut x) := congrArg (excess p u) e
      _ = _ := by simpa only [pow_one] using excess_scale p u (shortcut x) 1
  exact ⟨b,by have := b.bounds.1; omega⟩

theorem odd_bits (o : x%2=1) :
    Fusion.bits (x+1) = Fusion.bits (shortcut x+1) + 1 := by
  have e : 3*(x+1)=2*(shortcut x+1) := by have := odd_double o; omega
  have h := congrArg Fusion.bits e
  rw [Fusion.bits_even (by omega)] at h
  have m : Fusion.bits (3*(x+1)) = Fusion.bits (x+1) := by
    unfold Fusion.bits
    rw [Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3),zero_add]
  omega

theorem Strip.terminal {x : ℕ} (h : Strip p u x) : ∃ t z, Trail p u x t z ∧ Sink p u z := by
  by_cases g : Strip p u (shortcut x)
  · obtain ⟨t,z,tail,a⟩ := g.terminal
    exact ⟨t+1,z,tail.prepend h,a⟩
  · exact ⟨0,x,h.refl,h,g⟩
termination_by (excess p u x, Fusion.bits (x+1))
decreasing_by
  rcases Nat.mod_two_eq_zero_or_one x with e|o
  · exact Prod.Lex.left _ _ (h.next_even e).2
  · rcases (h.odd_mono o).eq_or_lt with eq|lt
    · rw [eq]
      exact Prod.Lex.right _ (by have := odd_bits o; omega)
    · exact Prod.Lex.left _ _ lt

theorem Sink.odd (h : Sink p u x) : x%2=1 :=
  (Nat.mod_two_eq_zero_or_one x).resolve_left (fun e => h.stop (h.member.next_even e).1)

theorem Sink.exit (h : Sink p u x) : orbit grow u (shortcut x) ≤ 2^p*shortcut x :=
  le_of_not_gt (fun t => h.stop ⟨t,h.member.odd_cap h.odd⟩)

theorem Sink.low (h : Sink p u x) : 2*excess p u x < 2^p :=
  lt_of_not_ge (fun e => h.stop (h.member.above h.odd e).1)

end
end PrefixForest
end ConjectureLab.Collatz
