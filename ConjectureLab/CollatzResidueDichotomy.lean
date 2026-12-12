module

public import ConjectureLab.CollatzPartnerResidues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A dichotomy for the occupied low binary blocks

A whole component consists either of classes dense in the binary
integers, or of classes with an exponentially small fraction of
occupied blocks. A single forbidden residue is enough for the
second conclusion. After a visit to one there is a common depth
bound for complete lists of representatives.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {n k r s : ℕ}

open Classical in
/-- The residues of members, with no limit on meeting depth. -/
def occupied (n r : ℕ) : Finset ℕ :=
  (range (2^r)).filter fun c => ∃ y, Same n y ∧ y%2^r=c

theorem dense_iff (pn : 0 < n) :
    Full n ↔ ∀ r, occupied n r = range (2^r) := by
  classical
  rw [full_iff_dense pn]
  constructor
  · intro g r
    exact filter_eq_self.mpr (fun c l => g r c (mem_range.mp l))
  · intro g r c l
    have h : c ∈ occupied n r := by rw [g]; exact mem_range.mpr l
    exact (mem_filter.mp h).2

/-- A finite rank forces few occupied blocks. The threshold can
depend on n, but the exponential rate does not. -/
theorem sparse_blocks (p : Rank n k) :
    ∃ S : ℕ, ∀ s ≥ S, 1680^s*(occupied n (839*s)).card ≤ 1679^s*2^(839*s) := by
  classical
  obtain ⟨S,_,f⟩ := few_failures
  obtain ⟨D,_,h⟩ := coverage
  refine ⟨S+D+k+1,fun s hs => ?_⟩
  have s0 : 0 < s := by omega
  have room := h (420*s) (by omega)
  apply f s (by omega) 0
  · intro c hc
    exact ⟨Nat.zero_le _,by simpa using mem_range.mp (mem_filter.mp hc).1⟩
  · intro c hc a
    obtain ⟨y,g,e⟩ := (mem_filter.mp hc).2
    have l := mem_range.mp (mem_filter.mp hc).1
    have eq : y ≡ c [MOD 2^(839*s)] := Eq.trans e (Nat.mod_eq_of_lt l).symm
    have b := (same_bits (d := 420*s) (k := s) eq (by omega)).mpr a
    have lt := p.bound ((same_saves g).mpr ⟨_,b⟩)
    omega

/-- A single forbidden residue, in any precision, forces exponential
decay of the fraction of occupied blocks. -/
theorem missing_block (pn : 0 < n) (a : occupied n r ≠ range (2^r)) :
    ∃ S : ℕ, ∀ s ≥ S, 1680^s*(occupied n (839*s)).card ≤ 1679^s*2^(839*s) := by
  obtain ⟨k,p⟩ := rank_exists (show ¬Full n from fun f => a ((dense_iff pn).mp f r))
  exact sparse_blocks p

/-- After reaching one, every block of width r is realized by
depth A + 210*(r+19*9^(h+1)) whenever r+2 ≤ 3*(h+1). -/
theorem complete_after_one (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ r h d : ℕ, r+2 ≤ 3*(h+1) →
      A+210*(r+19*9^(h+1)) ≤ d → Complete n d r := by
  obtain ⟨A,p,g⟩ := after_one pn reach
  refine ⟨A+2,fun r h d l high => ?_⟩
  apply complete_of_can pn (g d (r+19*9^(h+1)) (by omega)) h l (by omega)
  rw [← pow_mul,mul_comm (h+1),pow_mul]
  change r+19*9^(h+1) ≤ _
  omega

/-- A time budget growing only linearly with the width still
supplies all blocks with a bounded number of odd decisions. -/
theorem thin_after_one (pn : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ r b d : ℕ, A+210*(r+period b) ≤ d →
      ∀ c < 2^r, oddSteps r c ≤ b → Present n d r c := by
  obtain ⟨A,p,g⟩ := after_one pn reach
  refine ⟨A,fun r b d high c hc le => ?_⟩
  have l : period (oddSteps r c) ≤ period b :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) le)
  have := oddSteps_le r c
  exact one_position pn (g d (r+period b) high) hc (by omega) (by omega)

end
end Positions
end ConjectureLab.Collatz
