module

public import ConjectureLab.CollatzDualLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One more reading is necessary at every prescribed odd depth
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

structure Match (x y t d : ℕ) : Prop where
  clock : Clock x t d
  positive : 0 < y
  same : ∀ a ≤ d+2, reading y a = reading x a
  next : reading y (d+3)+1 = reading x (d+3)

theorem Seed.matches (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) : Match x (x+i) t d := by
  have p : 0 < x+i := by omega
  have u := f.same a b g (show d+2 ≤ d+2 by omega)
  have l := f.same a b g (show d ≤ d+2 by omega)
  have z := (from_clock f.clock d).mpr le_rfl
  have r : ¬signal (x+i) d := by
    intro h
    have e := signal_exact p h
    rw [l,(signal_of_power f.clock.pos f.clock.hit).1] at e
    have q := (f.late a b g (Nat.zero_le n)).1
    rw [add_zero,pow_zero,mul_one] at q
    exact q.ne e.symm
  refine ⟨f.clock,p,fun _ => f.same a b g,?_⟩
  unfold signal at z r
  rw [l,← z,show d+3=d+1+2 by omega,shifted p,shifted f.clock.pos] at r
  rw [show d+3=d+1+2 by omega,shifted p,shifted f.clock.pos]
  rw [shifted p,shifted f.clock.pos] at u
  have c := stride p d
  have q := stride f.clock.pos d
  have y : position x (d+1) = position x d+2 := by
    rw [position,position,f.clock.later,f.clock.hit,Nat.log_pow (by decide),Nat.log_pow (by decide)]
  omega

theorem Match.excludes (f : Match x y t d) : ¬signal y d := by
  intro h
  have l := (from_clock f.clock d).mpr le_rfl
  unfold signal at h l
  rw [f.same d (by omega)] at h
  have := f.next
  omega

theorem Match.lower (f : Match x y t d) (c : Clock y s k) : d < k :=
  lt_of_not_ge (fun l => f.excludes ((from_clock c d).mpr l))

theorem Seed.delay_bound (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) (c : Clock (x+i) s k) :
    2*d+t < 2*k+(Nat.log 2 (offset d i)+1) ∧
    4*(t+d)+5*t < 4*(s+k)+5*(Nat.log 2 (offset d i)+1) := by
  obtain ⟨e,u,_,v⟩ := f.offset_eq a b g
  exact rem_ordinary c e u v (Nat.lt_pow_succ_log_self (by decide) _)

end
end ConjectureLab.Collatz.BinaryReadings
