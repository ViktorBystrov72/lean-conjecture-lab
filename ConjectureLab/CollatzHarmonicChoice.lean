module

public import ConjectureLab.CollatzHarmonicLeaders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One canonical path to each odd target

Use the odd targets in the first ternary block. Choosing the
least among the fastest starts gives exactly one leader at each
target. A start can appear at most once in the block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def block (d : ℕ) : Finset ℕ := (units d).filter fun y => ¬2 ∣ y

structure Chosen (d x y : ℕ) : Prop where
  leader : Leader d x
  mem : y ∈ block d
  path : Path (cost d y) d x y

def Active (d x : ℕ) : Prop := ∃ y, Chosen d x y

theorem Chosen.read (a : Chosen d x y) : Read d x (cost d y) y :=
  ⟨Frontier.image_of_path a.path,(mem_filter.mp a.mem).2⟩

theorem Chosen.start (a : Chosen d x y) (b : Chosen d z y) : x = z :=
  a.leader.unique b.leader (a.read.1.trans b.read.1.symm)

theorem Chosen.target (a : Chosen d x y) (b : Chosen d x z) : y = z := by
  have h : cost d y = cost d z :=
    (b.read.div_iff.mp ⟨_,a.read.1⟩).antisymm (a.read.div_iff.mp ⟨_,b.read.1⟩)
  rw [← a.path.1,h,b.path.1]

theorem chosen_exists (h : y ∈ block d) : ∃ x, Chosen d x y := by
  classical
  obtain ⟨l,o⟩ := mem_filter.mp h
  have u := (mem_filter.mp l).2
  have pd : 0 < d := by
    by_contra! z
    have b := mem_range.mp (mem_filter.mp l).1
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at b
    omega
  have ex := cost_spec d u
  let x := Nat.find ex
  have p : Path (cost d y) d x y := Nat.find_spec ex
  have px : 0 < x := floor_one u x _ p.1
  have r : Read d x (cost d y) y := ⟨Frontier.image_of_path p,o⟩
  refine ⟨x,⟨⟨px,fun v => ?_,?_⟩,h,p⟩⟩
  · have := (r.can_iff px pd).mp v
    omega
  · intro z e
    have pz : 0 < z := (Same.pos (show Same x z from ⟨d,e.symm⟩) px)
    exact Nat.find_min' ex (Frontier.path_to_odd pz (e.trans r.1) o)

theorem Chosen.short_start (a : Chosen d x y) : x < 2^cost d y := by
  have e := (shortcut_digit_split (cost d y) x).2.2
  rw [a.path.1,a.path.2,Nat.div_eq_of_lt
    (mem_range.mp (mem_filter.mp (mem_filter.mp a.mem).1).1)] at e
  exact (Nat.div_eq_zero_iff.mp e).resolve_left (Nat.two_pow_pos _).ne'

theorem Leader.active (a : Leader d x) (l : x < 2^d) : Active d x := by
  have pd : 0 < d := by
    have := a.pos
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at l
    omega
  obtain ⟨t,y,r⟩ := read_exists a.pos d
  have p := Frontier.path_to_odd a.pos r.1 r.2
  have dt := p.2.ge.trans (oddSteps_le _ _)
  have small : x < 2^t*1 := by
    rw [mul_one]
    exact l.trans_le (Nat.pow_le_pow_right (by decide) dt)
  have b := shortcut_block_lt small
  rw [p.1,p.2,mul_one] at b
  have e : cost d y = t := (cost_le p).antisymm (by
    by_contra! h
    exact a.fast ((r.can_iff a.pos pd).mpr (by omega)))
  exact ⟨y,a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr b,r.unit a.pos pd⟩,r.2⟩,
    by rwa [e]⟩

end
end OddMass
end ConjectureLab.Collatz
