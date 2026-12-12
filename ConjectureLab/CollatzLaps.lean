module

public import ConjectureLab.CollatzTrack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The joint logarithmic cost of positive Collatz cycles

A lap has a distinguished start and visits each vertex exactly once.
The total gap of any finite set of disjoint laps is bounded uniformly,
and the bound decays geometrically in the bit length of a common floor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

def periodicPoints : Set ℕ := {x | ∃ p > 0, orbit shortcut p x = x}

theorem returns_after {n p : ℕ} (loop : orbit shortcut p n = n) (i : ℕ) :
    orbit shortcut p (orbit shortcut i n) = orbit shortcut i n := by
  rw [← shortcut_orbit_add, Nat.add_comm, shortcut_orbit_add, loop]

theorem returns_mul {n p : ℕ} (loop : orbit shortcut p n = n) (i : ℕ) :
    orbit shortcut (p*i) n = n := by
  induction i with
  | zero => simp [orbit]
  | succ i ih => rw [Nat.mul_succ, shortcut_orbit_add, ih, loop]

theorem periodic_track : Track periodicPoints := by
  constructor
  · rintro n ⟨p, hp, loop⟩
    exact ⟨p, hp, returns_after loop 1⟩
  · rintro n ⟨p, hp, pn⟩ m ⟨q, hq, qm⟩ same
    have b := returns_mul pn q
    have c := returns_mul qm p
    rw [Nat.mul_comm] at c
    have pos := Nat.mul_pos hp hq
    obtain ⟨i, e⟩ : ∃ i, p*q = i+1 := ⟨p*q-1, by omega⟩
    rw [e, orbit, same] at b
    rw [e, orbit] at c
    exact b.symm.trans c

def vertices (n p : ℕ) : Finset ℕ := (range p).image (fun i => orbit shortcut i n)

structure Lap (n p : ℕ) : Prop where
  pos : 0 < n
  long : 0 < p
  loop : orbit shortcut p n = n
  simple : Set.InjOn (fun i => orbit shortcut i n) ↑(range p)

theorem Lap.sub {n p : ℕ} (c : Lap n p) : ↑(vertices n p) ⊆ periodicPoints := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact ⟨p, c.long, returns_after c.loop i⟩

theorem Lap.start {n p : ℕ} (c : Lap n p) : n ∈ vertices n p :=
  mem_image.mpr ⟨0, mem_range.mpr c.long, rfl⟩

theorem Lap.least {n p x q : ℕ} (c : Lap n p) (hx : x ∈ vertices n p)
    (pos : 0 < q) (loop : orbit shortcut q x = x) : p ≤ q := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  have hn := c.sub c.start
  have hy := (periodic_track.iterate q).1 hn
  have back : orbit shortcut q n = n := by
    apply (periodic_track.iterate i).2 hy hn
    rw [← shortcut_orbit_add, Nat.add_comm, shortcut_orbit_add, loop]
  by_contra! lt
  have zero : q = 0 := c.simple (mem_range.mpr lt) (mem_range.mpr c.long) back
  omega

theorem Lap.disjoint {n p m q : ℕ} (c : Lap n p) (d : Lap m q) (ne : p ≠ q) :
    Disjoint (vertices n p) (vertices m q) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, ei⟩ := mem_image.mp hx
  obtain ⟨j, _, ej⟩ := mem_image.mp hy
  exact ne (le_antisymm (c.least hx d.long (ej ▸ returns_after d.loop j))
    (d.least hy c.long (ei ▸ returns_after c.loop i)))

noncomputable def gap (p u : ℕ) := p * Real.log 2 - u * Real.log 3

theorem Lap.positive {n p : ℕ} (c : Lap n p) : 0 < gap p (oddSteps p n) := by
  have lt : (3 : ℝ) ^ oddSteps p n < 2 ^ p := by
    exact_mod_cast cycle_strict_slope c.pos c.long c.loop
  have b := Real.log_lt_log (by positivity) lt
  rw [Real.log_pow, Real.log_pow] at b
  exact sub_pos.mpr b

theorem Lap.bound {n p : ℕ} (c : Lap n p) :
    gap p (oddSteps p n) ≤ ∑ x ∈ vertices n p, 1 / ((x : ℝ) + 1) := by
  rw [vertices, sum_image c.simple]
  have b := adjusted_exp_bound p n
  rw [adjusted, c.loop, mul_comm ((2 : ℝ)^p), mul_div_assoc] at b
  have le := le_of_mul_le_mul_left b (by positivity)
  have z := (Real.log_le_iff_le_exp (by positivity)).mpr le
  rwa [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at z

/-- The starts may be chosen anywhere in their cycles. A common lower
bound on the vertices, not just the starts, is needed. -/
theorem joint_gap {ι : Type*} {s : Finset ι} {n p : ι → ℕ}
    (laps : ∀ i ∈ s, Lap (n i) (p i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (n i) (p i)))
    (k : ℕ) (lo : ∀ i ∈ s, ∀ x ∈ vertices (n i) (p i), 2^k ≤ x) :
    ∑ i ∈ s, gap (p i) (oddSteps (p i) (n i)) ≤ 267 * (97/100 : ℝ)^k := by
  calc
    _ ≤ ∑ i ∈ s, ∑ x ∈ vertices (n i) (p i), 1 / ((x : ℝ)+1) :=
      sum_le_sum fun i hi => (laps i hi).bound
    _ ≤ _ := by
      rw [← sum_biUnion sep]
      apply periodic_track.cost k
      · intro x hx
        obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
        exact (laps i hi).sub mem
      · intro x hx
        obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hx
        exact lo i hi x mem

end Periods
end ConjectureLab.Collatz
