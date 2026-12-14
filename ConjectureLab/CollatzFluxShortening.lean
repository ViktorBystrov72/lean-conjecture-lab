module

public import ConjectureLab.CollatzFluxRestricted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A bound on the number of steps in a finite set

Each positive value in a restricted iteration comes from a
path. Truncating it at the first visit to its target keeps it
inside the set and can only raise its mass.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

theorem confined_witness (a : 0 < confined A n y) :
    ∃ x t, Within A x t ∧ t < n ∧ orbit shortcut t x = y ∧ confined A n y = carried t x := by
  induction n generalizing y with
  | zero => exact (lt_irrefl _ a).elim
  | succ n ih =>
    have m : y ∈ A := by
      by_contra h
      exact a.ne' (confined_support A _ _ h)
    have hy : 0 < y := by
      by_contra! z
      have b := a.trans_le (confined_le A _ y)
      simp [show y = 0 by omega] at b
    rw [confined_at m] at a ⊢
    rcases lt_or_ge (supply y) (update (confined A n) y) with r|r
    · obtain ⟨z,hz,e⟩ := parent_attains r
      rw [e] at a
      obtain ⟨x,t,w,l,p,k⟩ := ih (pos_of_mul_pos_right a (discount_nonneg _))
      have u : orbit shortcut (t+1) x = y := by rw [shortcut_orbit_add,p]; exact hz
      exact ⟨x,t+1,w.next (u ▸ m),by omega,u,by rw [carried_next w.1,p,e,k]⟩
    refine ⟨y,0,⟨hy,?_⟩,Nat.succ_pos _,rfl,?_⟩
    · intro i l
      rw [show i = 0 by omega]
      exact m
    rw [carried_start]
    exact r.antisymm (update_supply _ _)

theorem first_short (w : Within A x t) (a : First y t x) : t < A.card := by
  let f := fun i => orbit shortcut i x
  have maps (i : ℕ) (m : i ∈ range (t+1)) : f i ∈ A := w.2 _ (Nat.le_of_lt_succ (mem_range.mp m))
  have inj : Set.InjOn f ↑(range (t+1)) := by
    intro i im j jm e
    have hi := Nat.le_of_lt_succ (mem_range.mp im)
    have hj := Nat.le_of_lt_succ (mem_range.mp jm)
    have l := a.shift hi
    change f i = f j at e
    change First y (t-i) (f i) at l
    rw [e] at l
    have z := l.time (a.shift hj)
    omega
  simpa only [card_range,Nat.succ_le_iff] using card_le_card_of_injOn f maps inj

def profile (A : Finset ℕ) := confined A A.card

theorem profile_all (w : Within A x t) (e : orbit shortcut t x = y) :
    carried t x ≤ profile A y := by
  obtain ⟨i,h⟩ := first_exists ⟨_,e⟩
  have l : i ≤ t := le_of_not_gt fun p => h.2 _ p e
  have p := w.prefix l
  have a := confined_allowed p (first_short p h)
  rw [h.1] at a
  exact ((carried_strict w.1).antitone l).trans a

theorem confined_le_profile (A : Finset ℕ) (n : ℕ) : confined A n ≤ profile A := by
  intro y
  rcases lt_or_ge 0 (confined A n y) with p|p
  · obtain ⟨x,t,h,_,e,r⟩ := confined_witness p
    exact r.trans_le (profile_all h e)
  exact p.trans (confined_nonneg _ _ _)

end
end Flux
end ConjectureLab.Collatz
