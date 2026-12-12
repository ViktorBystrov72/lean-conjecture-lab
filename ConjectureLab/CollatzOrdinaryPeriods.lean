module

public import ConjectureLab.CollatzPeriodSparsity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Least periods for the ordinary and shortcut Collatz maps

Transfer the period estimates to the ordinary map, including the
minimality of the return time and arbitrary starting points on a lap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

structure FirstReturn (f : ℕ → ℕ) (n p : ℕ) : Prop where
  pos : 0 < n
  long : 0 < p
  loop : orbit f p n = n
  least : ∀ q > 0, orbit f q n = n → p ≤ q

def Length (f : ℕ → ℕ) (p : ℕ) : Prop := ∃ n, FirstReturn f n p

private theorem add_steps (f : ℕ → ℕ) (a b n : ℕ) :
    orbit f (a+b) n = orbit f b (orbit f a n) := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem FirstReturn.advance {f : ℕ → ℕ} {n p : ℕ} (h : FirstReturn f n p)
    (pos : 0 < f n) : FirstReturn f (f n) p := by
  have turn (k : ℕ) : orbit f k (f n) = f (orbit f k n) := by
    rw [← show orbit f 1 n = f n from rfl, ← add_steps, Nat.add_comm, add_steps]
    rfl
  refine ⟨pos, h.long, by rw [turn, h.loop], fun q hq same => h.least q hq ?_⟩
  have loop : orbit f (p-1) (f n) = n := by
    have e := h.loop
    rwa [show p = p-1+1 by have := h.long; omega, orbit] at e
  calc
    _ = orbit f q (orbit f (p-1) (f n)) := by rw [loop]
    _ = n := by rw [← add_steps, Nat.add_comm, add_steps, same, loop]

theorem FirstReturn.odd {f : ℕ → ℕ} {n p : ℕ} (h : FirstReturn f n p)
    (half : ∀ r, r % 2 = 0 → f r = r/2) :
    ∃ m, FirstReturn f m p ∧ m % 2 = 1 ∧ ∃ i, orbit f i n = m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have pos := h.pos
      have e := half n he
      obtain ⟨m, loop, odd, i, hit⟩ := ih (f n) (by omega) (h.advance (by omega))
      exact ⟨m, loop, odd, i+1, hit⟩
    exact ⟨n, h, by omega, 0, rfl⟩

theorem first_iff_lap (n p : ℕ) : FirstReturn shortcut n p ↔ Lap n p := by
  refine ⟨fun h => ⟨h.pos, h.long, h.loop, ?_⟩,
    fun h => ⟨h.pos, h.long, h.loop, fun _ => h.least h.start⟩⟩
  have mem : n ∈ periodicPoints := ⟨p, h.long, h.loop⟩
  have clash (i j : ℕ) (lt : i < j) (hi : j < p)
      (e : orbit shortcut i n = orbit shortcut j n) : False := by
    have eq : orbit shortcut (j-i) n = n := by
      apply (periodic_track.iterate i).2 ((periodic_track.iterate _).1 mem) mem
      rw [← shortcut_orbit_add, Nat.sub_add_cancel lt.le, e]
    have := h.least (j-i) (by omega) eq
    omega
  intro i hi j hj e
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (clash i j lt (mem_range.mp hj) e).elim
  · exact eq
  exact (clash j i gt (mem_range.mp hi) e.symm).elim

theorem expand (k n : ℕ) :
    orbit step (k+oddSteps k n) n = orbit shortcut k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n % 2 = 0
    · rw [oddSteps, ite_eq_left h, Nat.succ_add, orbit, orbit,
        show step n = shortcut n by simp [step, shortcut, h]]
      exact ih _
    · have e : (3*n+1) % 2 = 0 := by omega
      rw [oddSteps, ite_eq_right h, Nat.succ_add, Nat.add_succ, orbit, orbit, orbit,
        show step (step n) = shortcut n by simp [step, shortcut, h, e], ih]

theorem contract_to_odd {m : ℕ} (odd : m % 2 = 1) (q n : ℕ) (hit : orbit step q n = m) :
    ∃ k, orbit shortcut k n = m ∧ q = k+oddSteps k n := by
  induction q using Nat.strong_induction_on generalizing n with
  | ind q ih =>
    cases q with
    | zero => exact ⟨0, hit, rfl⟩
    | succ q =>
      by_cases he : n % 2 = 0
      · have aux : orbit step q (shortcut n) = m := by
          simpa [orbit, step, shortcut, he] using hit
        obtain ⟨k, hk, eq⟩ := ih q (by omega) _ aux
        exact ⟨k+1, hk, by rw [oddSteps, ite_eq_left he]; omega⟩
      · have z : (3*n+1) % 2 = 0 := by omega
        cases q with
        | zero => simp [orbit, step, he] at hit; omega
        | succ q =>
          have aux : orbit step q (shortcut n) = m := by
            simpa [orbit, step, shortcut, he, z] using hit
          obtain ⟨k, hk, eq⟩ := ih q (by omega) _ aux
          exact ⟨k+1, hk, by rw [oddSteps, ite_eq_right he]; omega⟩


private theorem time_mono {i j : ℕ} (lt : i < j) (n : ℕ) :
    i+oddSteps i n < j+oddSteps j n := by
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le lt.le
  rw [eq, oddSteps_add]
  omega

theorem shortcut_length (p : ℕ) : Length shortcut p ↔ Reading 1 0 p := by
  simp [Length, Reading, first_iff_lap]

theorem ordinary_length (q : ℕ) : Length step q ↔ Reading 1 1 q := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨n, h, odd, _⟩ := hs.odd (by intro r he; simp [step, he])
    obtain ⟨p, loop, eq⟩ := contract_to_odd odd q n h.loop
    have pos : 0 < p := by
      have b := h.long
      by_contra! lt
      simp [show p = 0 by omega, oddSteps] at eq
      omega
    refine ⟨n, p, (first_iff_lap n p).mp ⟨h.pos, pos, loop, ?_⟩, by simpa using eq⟩
    intro i hi hit
    have early := h.least (i+oddSteps i n) (by omega) (by rw [expand, hit])
    exact le_of_not_gt fun lt => by have := time_mono lt n; omega
  · rintro ⟨s, p, c, eq⟩
    obtain ⟨n, h, odd, i, e⟩ := ((first_iff_lap s p).mpr c).odd
      (by intro r he; simp [shortcut, he])
    have same : oddSteps p n = oddSteps p s := by
      have le : oddSteps (i+p) s = oddSteps (p+i) s := by rw [Nat.add_comm]
      rw [oddSteps_add, oddSteps_add p, c.loop, e] at le
      omega
    have clock : q = p+oddSteps p n := by simpa [same] using eq
    refine ⟨n, h.pos, by have := h.long; omega, by rw [clock, expand, h.loop], ?_⟩
    intro j hj hit
    obtain ⟨k, ret, time⟩ := contract_to_odd odd j n hit
    have kp : 0 < k := by
      by_contra! gt
      simp [show k = 0 by omega, oddSteps] at time
      omega
    rcases (h.least k kp ret).eq_or_lt with e | lt
    · rw [clock, time, e]
    rw [clock, time]
    exact (time_mono lt n).le

theorem ordinary_strong_windows (N : ℕ) :
    ∃ Q > N, ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+Q ∧ Length step i) →
      s.card^45 ≤ 288^45 * Q^22 := by
  simpa only [ordinary_length] using strong_windows (a := 1) (b := 1) (by decide) N

theorem ordinary_zero_density (q : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ i ∈ s, A ≤ i ∧ i < A+N ∧ Length step i) → q*s.card ≤ N := by
  simpa only [ordinary_length] using zero_density (a := 1) (b := 1) (by decide) q

end Periods
end ConjectureLab.Collatz
