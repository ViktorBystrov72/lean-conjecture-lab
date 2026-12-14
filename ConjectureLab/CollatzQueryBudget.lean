module

public import ConjectureLab.CollatzQueryPacking

/-!
# A finite test for an upper bound on the number of odd inputs

Among n successive block ends different from 1 with distinct
successors, at most 3^b can carry labels at most b+1.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Blocks

open Finset Delays

variable {x n t d i j b L : ℕ}

def capped (x n b : ℕ) := ∑ i ∈ range n, min (label x i) b

theorem layer (x n b : ℕ) :
    capped x n (b+1) + ((range n).filter fun i => label x i ≤ b).card =
      capped x n b + n := by
  have e (i : ℕ) :
      min (label x i) (b+1) + (if label x i ≤ b then 1 else 0) = min (label x i) b + 1 := by
    split <;> omega
  have a := sum_congr (s₁ := range n) rfl (fun i _ => e i)
  simpa only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one,card_range,capped]
    using a

theorem capped_lower (p : 0 < x) (a : sample x n ≠ 1) (s : Separate x n) (b : ℕ) :
    2*n*(b+1)+1 ≤ 2*capped x n (b+1) + 3^b := by
  induction b with
  | zero =>
    have e : capped x n 1 = n := by
      have r := sum_congr (s₁ := range n) rfl fun i h =>
        min_eq_right (show 1 ≤ label x i from label_pos p a (mem_range.mp h))
      simpa [capped] using r
    rw [e,pow_zero]
    omega
  | succ b ih =>
    have l := layer x n (b+1)
    have h := small_labels p s b
    rw [Nat.mul_succ (2*n),pow_succ]
    omega

theorem cost (p : 0 < x) (a : sample x n ≠ 1) (s : Separate x n) (b : ℕ) :
    2*n*(b+1)+1 ≤ 2*odds x n + 3^b := by
  have l : capped x n (b+1) ≤ odds x n := sum_le_sum fun _ _ => min_le_left _ _
  exact (capped_lower p a s b).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) _)

theorem before_separate (c : Clock x t d) (a : sample x n ≠ 1) : Separate x n := by
  have sep (i j : ℕ) (l : i < j) (v : j < n) : sample x (i+2) ≠ sample x (j+2) := by
    have g : sample x (i+2) ≠ 1 := fun h => a (one_stays x h (by omega))
    intro e
    exact (repeated_sample c.pos (by omega : i+2 < j+2) e g).1 ⟨_,c.first.2.1⟩
  intro i hi j hj e
  rcases lt_trichotomy i j with l|l|l
  · exact (sep i j l (mem_range.mp hj) e).elim
  · exact l
  exact (sep j i l (mem_range.mp hi) e.symm).elim

theorem odds_le (c : Clock x t d) (n : ℕ) : odds x n ≤ d := by
  rw [← (follow c.pos n).2]
  exact (oddSteps_mono (no_overshoot c n) x).trans_eq c.path.2

/-- The right side is a bounded calculation for any positive x.
The left side includes existence of a first visit. -/
theorem deadline (p : 0 < x) (h : 2*L+3^b < 2*n*(b+1)+1) :
    (∃ t d, Clock x t d ∧ d ≤ L) ↔ sample x n = 1 ∧ odds x n ≤ L := by
  constructor
  · rintro ⟨t,d,c,l⟩
    have z := (odds_le c n).trans l
    refine ⟨?_,z⟩
    by_contra a
    have := cost p a (before_separate c a) b
    omega
  rintro ⟨e,l⟩
  exact ⟨_,_,at_one p e,l⟩

end ConjectureLab.Collatz.Blocks
