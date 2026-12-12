module

public import ConjectureLab.CollatzDefectCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The worst inverse time at a prescribed odd count

Here the final start may be divisible by three. This clock controls
the uniform error at the same depth in both directions, up to the
error propagated from the preceding depth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {d t n m : ℕ}

def CoverAll (d t : ℕ) : Prop := ∀ x : ℕ, ¬3 ∣ x → ∃ y, Path t d y x

theorem Supply.cover (s : Supply d t) : CoverAll d t := by
  intro x u
  obtain ⟨y,_,h⟩ := s x u
  exact ⟨y,h⟩

theorem Tight.cover (s : Tight d t) : CoverAll d t := by
  intro x u
  obtain ⟨y,h,_⟩ := s x u
  exact ⟨y,h⟩

theorem supplied (d : ℕ) : Supply d (4*d) := by
  intro x u
  obtain ⟨S,num,h⟩ := inverse_tree u (d := d) (Nat.zero_le d)
    (show 4*d + 2*0 ≤ 4*d by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (num.symm ▸ Nat.two_pow_pos 0)
  exact ⟨y,h y hy⟩

theorem CoverAll.length (s : CoverAll d t) : d ≤ t := by
  obtain ⟨y,p⟩ := s 1 (by decide)
  exact p.2.symm.le.trans (oddSteps_le _ _)

theorem CoverAll.pad (s : CoverAll d t) (le : t ≤ m) : CoverAll d m := by
  intro x u
  obtain ⟨y,p⟩ := s x u
  have q := p.pad (m-t)
  rw [Nat.sub_add_cancel le] at q
  exact ⟨_,q⟩

open Classical in
def worst (d : ℕ) := Nat.find (show ∃ t, CoverAll d t from ⟨_,(supplied d).cover⟩)

theorem worst_covers (d : ℕ) : CoverAll d (worst d) := by
  classical
  exact Nat.find_spec (show ∃ t, CoverAll d t from ⟨_,(supplied d).cover⟩)

theorem worst_le : worst d ≤ t ↔ CoverAll d t := by
  classical
  refine ⟨(worst_covers d).pad,fun h => ?_⟩
  exact Nat.find_min' (show ∃ t, CoverAll d t from ⟨_,(supplied d).cover⟩) h

theorem worst_bounds (d : ℕ) : d ≤ worst d ∧ worst d ≤ 4*d :=
  ⟨(worst_covers d).length,worst_le.mpr (supplied d).cover⟩

/-- The same depth suffices for the lower bound on every interval. -/
theorem worst_witness (pn : 0 < n) (hd : 0 < d) (b : ℕ) :
    ∃ i < width d, 2^worst d ≤ 2*defect d (2^(b+i)*n) := by
  have gt := hd.trans_le (worst_bounds d).1
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero gt.ne'
  by_contra! all
  have h : Block n b d k := by
    intro i w
    have t := all i w
    rw [hk,pow_succ'] at t
    omega
  have := worst_le.mpr (h.tight pn hd).cover
  omega

end
end Frontier
end ConjectureLab.Collatz
