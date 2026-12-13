module

public import ConjectureLab.CollatzLeftWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Forcing signals by comparing exact powers

A single power comparison forces a contact count on every safe
path, with no enumeration of paths or input heights. The offset
from one sector to another yields stronger bounds on longer windows.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

variable {t N : ℕ}

theorem height_compare (Z : ℕ → ℕ) (q : ℕ) (le : 3^a*(x+1) ≤ 3^b*(y+1)) :
    height Z q x+q*a ≤ height Z q y+q*b := by
  obtain ⟨u,eu⟩ : ∃ u, u+1=3^a*(x+1) :=
    ⟨_,Nat.sub_add_cancel (show 0 < 3^a*(x+1) by positivity)⟩
  obtain ⟨v,ev⟩ : ∃ v, v+1=3^b*(y+1) :=
    ⟨_,Nat.sub_add_cancel (show 0 < 3^b*(y+1) by positivity)⟩
  rw [← height_add Z q eu,← height_add Z q ev]
  exact height_mono Z q (by omega)

theorem LowerCycle.power (c : LowerCycle A Z B q) (h : Region A)
    (walk : ∀ i < t, Allowed (X i) (X (i+1))) (safe : ∀ i < t, Safe A Z q (X (i+1)))
    (lt : 2^t ≤ 3^k) : t*levels B q ≤ q*k+total Z q X t := by
  have e := c.path h walk safe
  have le := height_compare Z q ((binary_growth walk).trans (Nat.mul_le_mul_right _ lt))
  omega

theorem cover_84 (walk : ∀ i < 84, Allowed (X i) (X (i+1)))
    (safe : ∀ i < 84, Safe (Live 3) cell 19 (X (i+1))) :
    ∃ i < 84, Signal (X i) := by
  classical
  have e := cycle19.power region3 walk safe (by decide +kernel : 2^84 ≤ (3:ℕ)^53)
  rw [twelves,signal_count] at e
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < signals X 84 by omega)
  obtain ⟨lt,ok⟩ := mem_filter.mp hi
  exact ⟨i,mem_range.mp lt,ok⟩

def target (t N i : ℕ) := (i+t+19*(N+1)-8*(N+1))%19

def distance (t N i : ℕ) :=
  let j := target t N i
  (19*levels digit j+12*i+12*t-(19*levels digit i+12*j+N+1))/19

def Check (t N : ℕ) := ∀ i : Fin 19,
  Test cell digit 19 t N i.val (target t N i.val) (distance t N i.val)

set_option maxHeartbeats 4000000 in
theorem longer_checks : Check 167 1 ∧ Check 249 2 ∧ Check 330 3 := by
  simp only [Check,Test]
  decide +kernel

theorem longer (ok : Check t N) (walk : ∀ i < t, Allowed (X i) (X (i+1)))
    (safe : ∀ i < t, Safe (Live 3) cell 19 (X (i+1))) : N < signals X t := by
  rw [← signal_count]
  exact cycle19.window region3 (fun i li => ⟨_,_,ok ⟨i,li⟩⟩) walk safe

theorem two_signals (walk : ∀ i < 167, Allowed (X i) (X (i+1)))
    (safe : ∀ i < 167, Safe (Live 3) cell 19 (X (i+1))) : 2 ≤ signals X 167 :=
  longer longer_checks.1 walk safe

end
end CutPairs
end ConjectureLab.Collatz
