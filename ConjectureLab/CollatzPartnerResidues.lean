module

public import ConjectureLab.CollatzPositionCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Which classes are dense in the binary integers?

Unbounded savings are equivalent to having partners in every binary
residue class. A quantitative form works at a fixed odd depth and
on a specified part of any witness's path.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {d r k a c n m z j s t : ℕ}

def Present (n d r c : ℕ) : Prop :=
  ∃ y, orbit grow d y = orbit grow d n ∧ y%2^r = c

def Complete (n d r : ℕ) : Prop := ∀ c < 2^r, Present n d r c

theorem Present.later (p : Present n j r c) (l : j ≤ d) : Present n d r c := by
  obtain ⟨y,e,f⟩ := p
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨y,by rw [grow_add,grow_add j i n,e],f⟩

/-- Replace only the first a+j odd inputs of the witness, where a
is the count in the requested low block. -/
theorem realize_residue (pn : 0 < n) (b : Can d k n) (hc : c < 2^r)
    (a0 : oddSteps r c = a) (hj : 0 < j) (q : Cover a j s)
    (early : a+j ≤ d) (room : r+s ≤ k+(a+j)) :
    Present n d r c := by
  obtain ⟨m,f⟩ := b
  have pm := source_pos pn f
  obtain ⟨t,x,g⟩ := read_exists pm (a+j)
  have u := g.unit pm (by omega)
  have e := (path_to_odd pm g.1 g.2).2
  have lo := oddSteps_le t m
  have l : s ≤ k+t-r := by omega
  have p := binary_iff (t := k+t-r) hj hc
  rw [a0] at p
  obtain ⟨y,h,c0⟩ := p.mp (q.later l) x u
  have v : orbit grow (a+j) y = orbit grow (a+j) (2^k*m) := by
    rw [image_of_path h,grow_scale,g.1,← mul_assoc,← pow_add,
      Nat.add_sub_of_le (by omega : r ≤ k+t)]
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le early
  refine ⟨y,?_,c0⟩
  rw [grow_add,v,← grow_add,grow_scale,f]

theorem one_position (pn : 0 < n) (b : Can d k n) (hc : c < 2^r)
    (early : oddSteps r c+1 ≤ d)
    (room : r+period (oddSteps r c) ≤ k+(oddSteps r c+1)) :
    Present n d r c :=
  realize_residue pn b hc rfl (by decide : 0 < 1) ((one_iff _ _).mpr le_rfl) early room

theorem two_positions (pn : 0 < n) (b : Can d k n) (hc : c < 2^r)
    (h : ℕ) (l : oddSteps r c+2 ≤ 3*(h+1)) (early : oddSteps r c+2 ≤ d)
    (room : r+19*(3^(h+1))^2 ≤ k+(oddSteps r c+2)) :
    Present n d r c :=
  realize_residue pn b hc rfl (by decide : 0 < 2) (two_cover h l le_rfl) early room

theorem complete_of_can (pn : 0 < n) (b : Can d k n)
    (h : ℕ) (l : r+2 ≤ 3*(h+1)) (early : r+2 ≤ d)
    (room : r+19*(3^(h+1))^2 ≤ k+2) : Complete n d r := by
  intro c hc
  have := oddSteps_le r c
  exact two_positions pn b hc h (by omega) (by omega) (by omega)

theorem Complete.saving (a : Complete n d r) : Can d r n := by
  obtain ⟨y,e,p⟩ := a 0 (Nat.two_pow_pos _)
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero p
  exact ⟨m,by rw [← e,grow_scale]⟩

/-- For every fixed r the whole residue table becomes available
at one common finite depth. -/
theorem full_iff_complete (pn : 0 < n) : Full n ↔ ∀ r, ∃ d, Complete n d r := by
  constructor
  · intro g r
    obtain ⟨d,b⟩ := g (r+19*(3^(r+1))^2)
    exact ⟨d+r+2,complete_of_can pn (b.later (by omega : d ≤ d+r+2))
      r (by omega) (by omega) (by omega)⟩
  · intro g r
    obtain ⟨d,a⟩ := g r
    exact ⟨d,a.saving⟩

theorem full_iff_dense (pn : 0 < n) :
    Full n ↔ ∀ r, ∀ c < 2^r, ∃ y, Same n y ∧ y%2^r = c := by
  constructor
  · intro g r c hc
    obtain ⟨d,a⟩ := (full_iff_complete pn).mp g r
    obtain ⟨y,e,p⟩ := a c hc
    exact ⟨y,⟨d,e.symm⟩,p⟩
  · intro h r
    obtain ⟨y,a,p⟩ := h r 0 (Nat.two_pow_pos _)
    obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero p
    exact saves_iff.mpr ⟨_,a⟩

end
end Positions
end ConjectureLab.Collatz
