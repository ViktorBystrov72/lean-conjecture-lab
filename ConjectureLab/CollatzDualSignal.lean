module

public import ConjectureLab.CollatzDualStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The same two-position test from depth zero onwards
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

def signal (x d : ℕ) := reading x (d+3) = reading x d+6

theorem signal_window (p : 0 < x) (e : reading x d = t) :
    signal x d ↔ orbit shortcut 4 (orbit shortcut t (16*x)) = 1 := by
  have a := (reading_iff p d t).mp e
  rw [signal,e,reading_iff p]
  unfold OneAt at *
  rw [ones_add t 6,shortcut_orbit_add t 6,a.1]
  constructor
  · rintro ⟨l,_⟩
    exact six (shortcut_positive (by positivity) t) a.2 (by omega)
  intro h
  obtain ⟨_,_,b,c⟩ := last_window h
  exact ⟨by omega,c⟩

theorem signal_exact (p : 0 < x) (l : signal x d) :
    orbit grow d x = 2^reading x d := by
  let t := reading x d
  have e := (signal_window p (show reading x d=t by rfl)).mp l
  have a := ((reading_iff p d t).mp rfl).1
  have w := (last_window e).2.1
  have h := raw (show 0 < 16*x by positivity) (t+4)
  rw [ones_add,a,w,shortcut_orbit_add,e,Nat.log_one_right] at h
  have b : oddSteps (t+4) (16*x) = d := by have := height p; omega
  rw [← shortcut_orbit_add] at e
  have c := restore (t+4) (16*x)
  rw [b,e,mul_one,show 16=2^4 by rfl,grow_scale,add_comm t,pow_add] at c
  exact Nat.eq_of_mul_eq_mul_left (by positivity) c

theorem signal_of_power (p : 0 < x) (e : orbit grow d x = 2^t) :
    reading x d = t ∧ signal x d := by
  have g : orbit grow d (16*x) = 2^(t+4) := by
    rw [show 16=2^4 by rfl,grow_scale,e,← pow_add,add_comm]
  have b : Path (t+4) d (16*x) 1 :=
    Frontier.path_to_odd (by positivity) (by rw [g,mul_one]) (by decide)
  have q := b.1
  rw [shortcut_orbit_add] at q
  obtain ⟨l,c,_⟩ := last_window q
  have h := raw (show 0 < 16*x by positivity) (t+4)
  rw [b.1,b.2,Nat.log_one_right,ones_add,c] at h
  have u : reading x d = t := (reading_iff p d t).mpr ⟨by have := height p; omega,l⟩
  exact ⟨u,(signal_window p u).mpr q⟩

theorem power_iff (p : 0 < x) :
    orbit grow d x = 2^t ↔ reading x d = t ∧ signal x d := by
  refine ⟨signal_of_power p,?_⟩
  rintro ⟨rfl,h⟩
  exact signal_exact p h

end
end ConjectureLab.Collatz.BinaryReadings
