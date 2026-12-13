module

public import ConjectureLab.CollatzStripFork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Classification of paths inside the strip

Read time from the initial state to a specified terminal state z.
There are just two possible shapes. The first uses b odd inputs and
a even inputs. The second inserts a halving and one odd input between
those runs. The two steps cost two more places on the doubling chain.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def Shape (p u x t z : ℕ) : Prop :=
  ∃ a b, (t = b+a ∧ 2^a*excess p u z < 2^p ∧ Run b x (2^a*z)) ∨
    (t = b+(a+2) ∧ 2^(a+2)*excess p u z < 2^p ∧ Fork a b z x)

theorem Run.line (r : Run b x (2^a*z)) (h : Strip p u z)
    (l : 2^a*excess p u z < 2^p) :
    Trail p u x (b+a) z ∧ oddSteps (b+a) x = b := by
  obtain ⟨v,c⟩ := h.divide l
  obtain ⟨w,d⟩ := r.from_end v.first
  refine ⟨w.join v,?_⟩
  rw [oddSteps_add,d,show orbit shortcut b x = 2^a*z from w.endpt,c,add_zero]

theorem Shape.trail (f : Shape p u x t z) (h : Strip p u z) : Trail p u x t z := by
  obtain ⟨a,b,⟨rfl,l,r⟩|⟨rfl,l,r⟩⟩ := f
  · exact (r.line h l).1
  · exact (r.trace h l).1

theorem Shape.prepend_odd (f : Shape p u (shortcut x) t z) (o : x%2=1) :
    Shape p u x (t+1) z := by
  obtain ⟨a,b,⟨rfl,l,r⟩|⟨rfl,l,r⟩⟩ := f
  · exact ⟨a,b+1,.inl ⟨by omega,l,run_next.mpr ⟨o,r⟩⟩⟩
  · obtain ⟨y,g,q⟩ := fork_iff.mp r
    exact ⟨a,b+1,.inr ⟨by omega,l,fork_iff.mpr ⟨y,g,run_next.mpr ⟨o,q⟩⟩⟩⟩

theorem Shape.prepend_even (f : Shape p u y t z) (h : Strip p u z)
    (e : Strip p u (2*y)) : Shape p u (2*y) (t+1) z := by
  have sm := e.half.twice.mp e
  obtain ⟨a,b,⟨rfl,l,r⟩|⟨rfl,l,r⟩⟩ := f
  · have g := (h.scale_iff a).mpr l
    cases b with
    | zero =>
      rw [run_zero] at r
      subst y
      rw [excess_scale] at sm
      exact ⟨a+1,0,.inl ⟨by omega,by rw [pow_succ',mul_assoc]; exact sm,
        run_zero.mpr (by rw [pow_succ',mul_assoc])⟩⟩
    | succ b =>
      cases b with
      | zero =>
        obtain ⟨o,q⟩ := run_next.mp r
        rw [run_zero] at q
        have d : Strip p u (shortcut y) := by rw [q]; exact g
        have lt := (d.back_half o).mp sm
        rw [q,excess_scale] at lt
        refine ⟨a,0,.inr ⟨by omega,?_,fork_iff.mpr ⟨y,r,run_zero.mpr rfl⟩⟩⟩
        rw [add_comm a,pow_add,mul_assoc]
        exact lt
      | succ b => exact ((r.half g).not_gt sm).elim
  · exact ((r.trace h l).2.2.not_gt sm).elim

theorem Trail.shape (h : Trail p u x t z) : Shape p u x t z := by
  induction t generalizing x with
  | zero =>
    have e : x = z := h.endpt
    exact ⟨0,0,.inl ⟨rfl,by simpa using h.last.bounds.2,run_zero.mpr (by simpa using e)⟩⟩
  | succ t ih =>
    have f := ih h.tail
    rcases Nat.mod_two_eq_zero_or_one x with e|o
    · rw [even_eq e]
      exact f.prepend_even h.last (by rw [← even_eq e]; exact h.first)
    · exact f.prepend_odd o

theorem trail_iff_shape (h : Strip p u z) : Trail p u x t z ↔ Shape p u x t z :=
  ⟨Trail.shape,fun f => f.trail h⟩

end
end PrefixForest
end ConjectureLab.Collatz
