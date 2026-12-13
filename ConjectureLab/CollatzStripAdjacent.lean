module

public import ConjectureLab.CollatzStripRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Consecutive copies keep one rise count

The restored image at the next input may fall below its comparison
line. It stays too close to that line to land in any strip with a
different rise count. Thus a whole string of copies uses one count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem image_jump (x : ℕ) (l : k < u) :
    3 * orbit grow k x ≤ orbit grow u x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [grow_add]
  exact (Nat.mul_le_mul_right _ (show 3 ≤ 3^d from Nat.le_self_pow (by omega) 3)).trans
    (grow_lower _ _)

theorem Strip.adjacent (h : Strip p u x) (g : Strip p k (shortcut x)) : u=k := by
  rcases Nat.mod_two_eq_zero_or_one x with e|o
  · exact (h.next_even e).1.unique g
  obtain ⟨a,y,f⟩ := read_exists h.pos u
  have bound := h.odd_step o f
  have hi := h.odd_cap o
  have lo := g.1
  have upper := g.2
  have large := Nat.mul_le_mul_left (2^p) g.large
  rw [mul_add,mul_one] at upper hi
  rw [mul_comm (2^p) 3] at large
  rcases lt_trichotomy u k with l|eq|l
  · have j := image_jump (shortcut x) l
    nlinarith only [j,bound,large,upper,Nat.two_pow_pos a,h.bounds.1,Nat.two_pow_pos p]
  · exact eq
  · have j := image_jump (shortcut x) l
    nlinarith only [j,large,lo,hi,Nat.two_pow_pos p]

theorem Strip.next_iff (h : Strip p u x) :
    Prefix p (shortcut x) ↔ Strip p u (shortcut x) := by
  constructor
  · intro next
    obtain ⟨k,g,_⟩ := (prefix_iff (shortcut_positive h.pos 1)).mp next
    rwa [h.adjacent g]
  · exact Strip.ternary

theorem Sink.no_copy (h : Sink p u x) : ¬Prefix p (shortcut x) :=
  fun g => h.stop (h.member.next_iff.mp g)

theorem entry (h : Strip p u (shortcut x)) (v : ¬Prefix p x) :
    x%2=0 ∧ 2^p ≤ 2 * excess p u (shortcut x) := by
  have e := (Nat.mod_two_eq_zero_or_one x).resolve_right fun o => v (h.back_odd o).ternary
  exact ⟨e,le_of_not_gt fun low => v (by rw [even_eq e]; exact (h.twice.mpr low).ternary)⟩

def Copies (p x t : ℕ) : Prop := ∀ i ≤ t, Prefix p (path x i)

theorem Copies.trail (c : Copies p x t) (h : Strip p u x) :
    Trail p u x t (path x t) := by
  refine ⟨rfl,?_⟩
  intro i le
  induction i with
  | zero => exact h
  | succ i ih =>
    have g := c (i+1) le
    rw [path,shortcut_orbit_add] at g ⊢
    exact (ih (by omega)).next_iff.mp g

theorem Trail.copies (h : Trail p u x t z) : Copies p x t :=
  fun _ hi => (h.inside _ hi).ternary

theorem Copies.shape (c : Copies p x t) (px : 0<x) :
    ∃! u, Strip p u (path x t) ∧ Shape p u x t (path x t) := by
  obtain ⟨u,h,_⟩ := (prefix_iff px).mp (c 0 (by omega))
  have g := c.trail h
  exact ⟨u,⟨g.last,g.shape⟩,fun _ e => e.1.unique g.last⟩

theorem Copies.short (c : Copies p x t) (px : 0<x) : 27*t < 37*p := by
  obtain ⟨_,h,_⟩ := (prefix_iff px).mp (c 0 (by omega))
  have := (c.trail h).clock
  have := h.rate
  omega

theorem Prefix.block (h : Prefix p x) (px : 0<x) :
    ∃! t, Copies p x t ∧ ¬Prefix p (path x (t+1)) := by
  obtain ⟨_,s,_⟩ := (prefix_iff px).mp h
  obtain ⟨t,z,g,f⟩ := s.terminal
  refine ⟨t,⟨g.copies,?_⟩,?_⟩
  · rw [path,shortcut_orbit_add,show orbit shortcut t x=z from g.endpt]
    exact f.no_copy
  · rintro k ⟨c,n⟩
    exact le_antisymm (g.max_time f (c.trail s)) (le_of_not_gt fun l => n (g.copies _ l))

end
end PrefixForest
end ConjectureLab.Collatz
