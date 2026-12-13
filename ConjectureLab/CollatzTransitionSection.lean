module

public import ConjectureLab.CollatzTransitionSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Transition labels for the first return

A sufficiently high seed forces a transition regardless of the
parities in the segment. Every jump from a marked input on a
possible counterexample obeys the same list of eighteen labels.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {i j : Slot} {x z a b t h M : ℕ}

theorem word_pos : ∀ i : Slot, 0 < word i := by decide +kernel

theorem high_block (p : 0 < z) (w : x/3^a=z) (l : M+t ≤ a) :
    ∀ k ≤ t, M ≤ path x k := by
  intro k le
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  calc
    _ ≤ 2^k*2^M := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ 3^a := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (k+M)).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 3^a*z := Nat.le_mul_of_pos_right _ p
    _ ≤ x := (cylinder_bounds w).1
    _ ≤ 3^oddSteps k x*x := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := (shortcut_envelope k x).1

theorem Fits.positive (f : Fits i j t h z) : 0 < z := by
  have p := word_pos i
  rw [← f.start] at p
  omega

theorem Fits.forces (f : Fits i j t h z) (w : x/3^a=z)
    (late : h+t ≤ a) (high : ∀ k ≤ t, 8192 ≤ path x k) :
    ∃ b, Hop 8192 (path x) t i j (a+3) b ∧ oddSteps t x+(a+3)=b+h := by
  let b := oddSteps t x+a+3-h
  have tie : b+h=oddSteps t x+a+3 := Nat.sub_add_cancel (by omega)
  have first : Mark (path x 0) i (a+3) := f.first w
  have last : Mark (path x t) j b := f.last w late tie
  have bal := between_marks (fun k l => (by decide : 297 ≤ 8192).trans (high k l))
    (fun k _ => path_step _ k) first last
  rw [path_weight] at bal
  have one : visits (path x) t=1 := by have := f.balance; omega
  refine ⟨b,⟨f.pos,high,fun k _ => path_step _ k,first,last,?_⟩,by omega⟩
  intro k pk lk yes
  classical
  obtain ⟨v,eq⟩ := card_eq_one.mp one
  have u : 0=v := mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨mem_range.mpr f.pos,first.visit⟩))
  have r : k=v := mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨mem_range.mpr lk,yes⟩))
  omega

theorem Hop.jump (f : Hop 8192 (path x) t i j a b) : jumpTime x=t := by
  obtain ⟨p,_,d⟩ := jump_spec x
  rcases lt_trichotomy (jumpTime x) t with lt|eq|gt
  · exact (f.empty _ p lt (d.resolve_left (not_lt_of_ge (f.high _ lt.le)))).elim
  · exact eq
  · exact ((jump_first f.pos gt).2 f.last.visit).elim

theorem miss_hop (pn : 0 < x) (no : ¬ReachesOne step x) (first : Mark x i a) :
    ∃ j b, Hop 8192 (path x) (jumpTime x) i j a b := by
  obtain ⟨p,_,d⟩ := jump_spec x
  have v : Visit (nextVisit x) := d.resolve_left (not_lt_of_ge (high_miss pn no _))
  obtain ⟨j,b,hit⟩ := visit_mark.mp v
  exact ⟨j,b,p,fun k _ => high_miss pn no k,fun k _ => path_step _ k,first,hit,
    fun _ pk lk => (jump_first pk lk).2⟩

theorem on_orbit (pn : 0 < x) (no : ¬ReachesOne step x) (first : Mark x i a) :
    ∃ j b h, Mark (nextVisit x) j b ∧ (word i,word j,jumpTime x,h) ∈ entries ∧
      oddSteps (jumpTime x) x+a=b+h ∧ 20 ≤ jumpTime x ∧ jumpTime x ≤ 38 := by
  obtain ⟨j,b,f⟩ := miss_hop pn no first
  refine ⟨j,b,shift i j (jumpTime x),f.last,f.true_graph,?_,f.long le_rfl,f.short le_rfl⟩
  have tie := (f.difference (by decide)).1
  rwa [path_weight] at tie

end
end Transitions
end ConjectureLab.Collatz
