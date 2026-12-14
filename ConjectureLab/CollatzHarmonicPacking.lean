module

public import ConjectureLab.CollatzHarmonicChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One binary label per possible start in a shell

The union runs over every positive odd count. If a chosen start
lies above the binary cutoff, its path lasts beyond the cutoff
time. Its endpoint and odd count at that time already determine
the start among all the chosen starts above the cutoff.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

open Periods.Intervals

def Eligible (x : ℕ) : Prop := ∃ d, Active d x

theorem Eligible.pos (a : Eligible x) : 0 < x := by
  obtain ⟨_,_,a⟩ := a
  exact a.leader.pos

theorem Eligible.early (a : Eligible x) (l : 2^k ≤ x) :
    Leader (oddSteps k x) x := by
  obtain ⟨d,y,h⟩ := a
  have kt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (l.trans_lt h.short_start)
  exact h.leader.earlier ((oddSteps_mono kt.le x).trans_eq h.path.2)

theorem Eligible.separate (a : Eligible x) (b : Eligible z)
    (l : 2^k ≤ x) (r : 2^k ≤ z) (e : label k x = label k z) : x = z := by
  obtain ⟨f,g⟩ := Prod.mk.inj e
  have p := a.early l
  rw [g] at p
  apply p.unique (b.early r)
  rw [restore,← f,← restore,g]

variable {s : Finset ℕ}

theorem low_labels (a : ∀ x ∈ s, Eligible x) (l : ∀ x ∈ s, 2^t ≤ x)
    (h : ∀ x ∈ s, x < 2^t*32) (b : ∀ x ∈ s, oddSteps t x ≤ k) :
    s.card ≤ 48*3^k := by
  have single (u : Finset ℕ) (sub : u ⊆ s) (i : ℕ)
      (e : ∀ x ∈ u, oddSteps t x = i) : u.card ≤ 32*3^i := by
    rw [mul_comm,← card_range (3^i*32)]
    apply card_le_card_of_injOn (orbit shortcut t)
    · intro x hx
      have f := shortcut_block_lt (h x (sub hx))
      rw [e x hx] at f
      exact mem_range.mpr f
    · intro x hx z hz g
      exact (a x (sub hx)).separate (a z (sub hz)) (l _ (sub hx)) (l _ (sub hz))
        (Prod.ext g ((e x hx).trans (e z hz).symm))
  suffices ∀ u ⊆ s, ∀ m, (∀ x ∈ u, oddSteps t x ≤ m) → u.card ≤ 48*3^m from
    this _ (by exact fun _ hx => hx) k b
  intro u sub m
  induction m generalizing u with
  | zero =>
    intro low
    have c := single u sub 0 fun x hx => Nat.eq_zero_of_le_zero (low x hx)
    simpa using c.trans (show 32*3^0 ≤ 48*3^0 by decide)
  | succ m ih =>
    intro low
    let p (x : ℕ) := oddSteps t x = m+1
    have top := single (u.filter p) ((filter_subset _ _).trans sub) (m+1)
      fun _ hx => (mem_filter.mp hx).2
    have rest := ih (u.filter fun x => ¬p x) ((filter_subset _ _).trans sub) (by
      intro x hx
      obtain ⟨hu,ne⟩ := mem_filter.mp hx
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (low x hu) ne))
    rw [← card_filter_add_card_filter_not (s := u) p,pow_succ]
    rw [pow_succ] at top
    omega

end
end OddMass
end ConjectureLab.Collatz
