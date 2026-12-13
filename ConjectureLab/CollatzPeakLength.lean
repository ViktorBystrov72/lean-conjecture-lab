module

public import ConjectureLab.CollatzPeakChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Separating long continuations from terminal segments

For a fixed number of further steps, image labels distinguish all
vertices whose chosen paths continue that far. For the others,
the origin and the time modulo this number distinguish the vertices.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

def Continues (H y : ℕ) : Prop :=
  Winner Set.univ (orbit shortcut H y) (root y) (clock y+H)

theorem chain_inj (px : 0 < x) (py : 0 < y) (a : Continues H x) (b : Continues H y)
    (e : orbit shortcut H x = orbit shortcut H y) : x = y := by
  unfold Continues at a
  rw [e] at a
  obtain ⟨h,l⟩ := a.unique b
  have t : clock x = clock y := by omega
  exact (read px).symm.trans (by rw [h,t,read py])

theorem continues_of_le (px : 0 < x) (py : 0 < y)
    (e : root x = root y) (l : clock x+H ≤ clock y) : Continues H x := by
  have m := segment py l
  rw [shortcut_orbit_add,← e,read px] at m
  exact m

theorem terminal_gap (px : 0 < x) (py : 0 < y)
    (e : root x = root y) (a : ¬Continues H x) :
    clock y < clock x+H := lt_of_not_ge fun l => a (continues_of_le px py e l)

theorem terminal_inj (px : 0 < x) (py : 0 < y) (a : ¬Continues H x)
    (b : ¬Continues H y) (e : root x = root y) (m : clock x % H = clock y % H) :
    x = y := by
  have l := terminal_gap px py e a
  have r := terminal_gap py px e.symm b
  have d := Nat.mod_add_div (clock x) H
  have g := Nat.mod_add_div (clock y) H
  have t : clock x = clock y := by
    rcases lt_trichotomy (clock x / H) (clock y / H) with u | u | u
    · have h := Nat.mul_le_mul_left H (Nat.succ_le_of_lt u)
      rw [Nat.mul_succ] at h
      omega
    · rw [u] at d
      omega
    have h := Nat.mul_le_mul_left H (Nat.succ_le_of_lt u)
    rw [Nat.mul_succ] at h
    omega
  exact (read px).symm.trans (by rw [e,t,read py])

theorem long_count (pos : 0 < D) (inside : ∀ x ∈ A, B ≤ x ∧ x < B+D)
    (time : Intervals.Enough (D.log2+1) H) (good : ∀ x ∈ A, 0 < x ∧ Continues H x) :
    A.card^20 ≤ 12^20 * D^19 := by
  have inj : Set.InjOn (Intervals.label H) ↑A := by
    intro x hx y hy e
    obtain ⟨px,a⟩ := good _ hx
    obtain ⟨py,b⟩ := good _ hy
    exact chain_inj px py a b (Prod.mk.inj e).1
  simpa only [card_image_of_injOn inj] using Intervals.power pos inside time

end
end Peaks
end ConjectureLab.Collatz
