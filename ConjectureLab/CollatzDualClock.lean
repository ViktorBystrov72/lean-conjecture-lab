module

public import ConjectureLab.CollatzDualSignal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single change of truth value gives both first-arrival clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

theorem from_clock (c : Clock x t d) (a : ℕ) : signal x a ↔ d ≤ a := by
  constructor
  · intro h
    exact (c.member.mp (signal_exact c.pos h)).1
  intro l
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (signal_of_power c.pos (c.later s)).2

def onset (x d : ℕ) := signal x d ∧ (d=0 ∨ ¬signal x (d-1))

theorem onset_iff (c : Clock x t d) : onset x a ↔ a=d := by
  rw [onset,from_clock c,from_clock c]
  omega

theorem decode (p : 0 < x) : Clock x t d ↔ onset x d ∧ reading x d = t := by
  refine ⟨fun c => ⟨(onset_iff c).mpr rfl,(signal_of_power p c.hit).1⟩,?_⟩
  rintro ⟨l,rfl⟩
  have e := signal_exact p l.1
  obtain ⟨s,a,c⟩ := exists_clock p ((reaches_iff_grow p).mpr ⟨_,_,e⟩)
  obtain rfl := (onset_iff c).mp l
  rwa [(signal_of_power p c.hit).1]

theorem visit (p : 0 < x) : Arrival x n ↔ ∃ d, onset x d ∧ n = reading x d+d := by
  rw [Arrival,first_iff p]
  constructor
  · rintro ⟨t,d,c,rfl⟩
    exact ⟨d,((decode p).mp c).1,by rw [((decode p).mp c).2]⟩
  rintro ⟨d,h,rfl⟩
  exact ⟨_,d,(decode p).mpr ⟨h,rfl⟩,rfl⟩

theorem by_lengths (p : 0 < x) :
    ReachesOne step x ↔ ∃ d, signal x d := by
  rw [reaches_iff_grow p]
  exact ⟨fun ⟨_,_,e⟩ => ⟨_,(signal_of_power p e).2⟩,
    fun ⟨_,h⟩ => ⟨_,_,signal_exact p h⟩⟩

theorem unpadded (p : 0 < x) :
    ReachesOne step x ↔ ∃ a, triple x a := by
  constructor
  · intro r
    obtain ⟨_,d,c⟩ := exists_clock p r
    exact ⟨d,(power_triple p (c.later 2)).1⟩
  rintro ⟨_,h⟩
  exact (reaches_iff_grow p).mpr ⟨_,_,triple_power p h⟩

end
end ConjectureLab.Collatz.BinaryReadings
