module

public import ConjectureLab.CollatzOctaveTrim

/-!
# Certificate for the octave table

This file certifies the value of the budget

    budget (M, w, u) = sum over s in range u of (s+1) * bill M (w-s) (u-s)

at the parameters M = 2^75, w = 46, u = 12.  The auxiliary data are

    capacity M l = l+1 + (M + 2*l*l) / (2*3^l),   slots l = (389*(l-1)+664)/665,
    bill M w u = capacity M (w-1) * choose (slots (w-1)+u) (slots (w-1)+1).

Every summand of the sum is a closed arithmetic statement, so each one is
decided by the kernel.  The twelve lemmas are folded back into the total, and
the total is compared with the claimed bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

/-- Summand of the budget with index 0 (L = 45, K = 26, C = 52). -/
theorem table_term_0 : (0+1) * bill (2^75) (46-0) (12-0) = 62572758976 := by decide

/-- Summand of the budget with index 1 (L = 44, K = 26, C = 64). -/
theorem table_term_1 : (1+1) * bill (2^75) (46-1) (12-1) = 44586257408 := by decide

/-- Summand of the budget with index 2 (L = 43, K = 25, C = 101). -/
theorem table_term_2 : (2+1) * bill (2^75) (46-2) (12-2) = 21394060380 := by decide

/-- Summand of the budget with index 3 (L = 42, K = 24, C = 215). -/
theorem table_term_3 : (3+1) * bill (2^75) (46-3) (12-3) = 11940374160 := by decide

/-- Summand of the budget with index 4 (L = 41, K = 24, C = 559). -/
theorem table_term_4 : (4+1) * bill (2^75) (46-4) (12-4) = 9407567520 := by decide

/-- Summand of the budget with index 5 (L = 40, K = 23, C = 1594). -/
theorem table_term_5 : (5+1) * bill (2^75) (46-5) (12-5) = 5678864100 := by decide

/-- Summand of the budget with index 6 (L = 39, K = 23, C = 4701). -/
theorem table_term_6 : (6+1) * bill (2^75) (46-6) (12-6) = 3907870785 := by decide

/-- Summand of the budget with index 7 (L = 38, K = 22, C = 14022). -/
theorem table_term_7 : (7+1) * bill (2^75) (46-7) (12-7) = 1968688800 := by decide

/-- Summand of the budget with index 8 (L = 37, K = 22, C = 41988). -/
theorem table_term_8 : (8+1) * bill (2^75) (46-8) (12-8) = 982519200 := by decide

/-- Summand of the budget with index 9 (L = 36, K = 21, C = 125887). -/
theorem table_term_9 : (9+1) * bill (2^75) (46-9) (12-9) = 347448120 := by decide

/-- Summand of the budget with index 10 (L = 35, K = 20, C = 377587). -/
theorem table_term_10 : (10+1) * bill (2^75) (46-10) (12-10) = 91376054 := by decide

/-- Summand of the budget with index 11 (L = 34, K = 20, C = 1132688). -/
theorem table_term_11 : (11+1) * bill (2^75) (46-11) (12-11) = 13592256 := by decide

/-- The value of the whole budget at (2^75, 46, 12). -/
theorem table_total : budget (2^75) 46 12 = 162891377759 := by
  simp only [budget, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [table_term_0, table_term_1, table_term_2, table_term_3, table_term_4, table_term_5, table_term_6, table_term_7, table_term_8, table_term_9, table_term_10, table_term_11]

/-- The certified bound on the octave budget. -/
theorem table : budget (2^75) 46 12 ≤ 162891377759 := by
  calc budget (2^75) 46 12 = 162891377759 := table_total
    _ ≤ 162891377759 := Nat.le_refl _

end ConjectureLab.Collatz.Returns.Octave
