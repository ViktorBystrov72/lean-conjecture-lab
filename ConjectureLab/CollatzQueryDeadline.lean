module

public import ConjectureLab.CollatzQueryBudget

/-!
# An ordinary time budget and a bound on the number of blocks

An upper bound on time gives an upper bound on the odd count. The
procedure can stop as soon as this count exceeds its allowance.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Blocks

open Delays ResidueBounds

variable {x t n d L B : ℕ}

def order (L : ℕ) := Nat.log 3 (L+1)

def checks (L : ℕ) := (2*L+3^order L-1)/(2*(order L+1))+1

def allowance (x B : ℕ) := Nat.log 6 (2^B/x)

theorem checks_bound (L : ℕ) : checks L ≤ 3*L/(2*(order L+1))+1 := by
  have h : 3^order L ≤ L+1 := Nat.pow_log_le_self _ (by omega)
  exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

theorem checks_fit (L : ℕ) : 2*L+3^order L < 2*checks L*(order L+1)+1 := by
  let q := 2*(order L+1)
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp
    (Nat.lt_succ_self ((2*L+3^order L-1)/q))
  rw [show 2*checks L*(order L+1) = checks L*q by unfold q; ac_rfl]
  change 2*L+3^order L-1 < checks L*q at h
  omega

theorem bounded_odds (p : 0 < x) (L : ℕ) :
    (∃ t d, Clock x t d ∧ d ≤ L) ↔
      sample x (checks L) = 1 ∧ odds x (checks L) ≤ L := deadline p (checks_fit L)

theorem clock_budget (c : Clock x t d) :
    t+d ≤ B ↔ x ≤ 2^B ∧ d ≤ allowance x B := by
  have p := c.pos
  rw [← integer_time c,Nat.clog_le_iff_le_pow (by decide : 1<2)]
  by_cases l : x ≤ 2^B
  · have a := (Nat.div_pos l p).ne'
    rw [and_iff_right l,allowance,Nat.le_log_iff_pow_le (by decide) a,
      Nat.le_div_iff_mul_le p,mul_comm]
  have q : x ≤ x*6^d := Nat.le_mul_of_pos_right _ (by positivity)
  omega

/-- This equivalence also applies to a start with no first visit. -/
theorem by_time (p : 0 < x) (B : ℕ) :
    (∃ D ≤ B, Arrival x D) ↔
      x ≤ 2^B ∧ sample x (checks (allowance x B)) = 1 ∧
        odds x (checks (allowance x B)) ≤ allowance x B := by
  rw [← bounded_odds p]
  constructor
  · rintro ⟨D,l,a⟩
    obtain ⟨t,d,c,rfl⟩ := (first_iff p).mp a
    have h := (clock_budget c).mp l
    exact ⟨h.1,t,d,c,h.2⟩
  rintro ⟨v,t,d,c,l⟩
  exact ⟨t+d,(clock_budget c).mpr ⟨v,l⟩,c.first.2⟩

theorem next_width (p : 0 < x) (i : ℕ) :
    width (sample x (i+1)) ≤ 2*label x i := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  rw [pow_mul]
  exact (label_band p i).2.1.trans (Nat.pow_le_pow_left (by decide) _)

/-- If the previous block fits the allowance, completing one more
block stays within this many shortcut steps. -/
theorem work (p : 0 < x) (n : ℕ) : elapsed x (n+1) ≤ width x + 2*odds x n := by
  induction n with
  | zero => simp [elapsed,odds,sample,orbit]
  | succ n ih =>
    have a : odds x (n+1) = odds x n + label x n := Finset.sum_range_succ _ _
    rw [elapsed_succ,a,mul_add,← add_assoc]
    exact Nat.add_le_add ih (next_width p n)

theorem work_limit (p : 0 < x) (l : odds x n ≤ L) :
    elapsed x (n+1) ≤ width x + 2*L := (work p n).trans (by omega)

end ConjectureLab.Collatz.Blocks
