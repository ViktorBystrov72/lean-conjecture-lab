module

public import ConjectureLab.CollatzSparseWindowCertificates
public import ConjectureLab.CollatzSparseWindowScan

/-!
# Six simultaneous tests for pairs of odd runs

Each test inspects all possible intervening zero lengths at
once. Splitting the range of the first odd length limits
the size of a single kernel reduction.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

set_option maxHeartbeats 320000000
set_option maxRecDepth 20000

namespace Window

theorem eighth : Window 21 808 843 1300 := by
  refine scanned (C:=1272) (g:=36) (by decide +kernel) ?_
  iterate 3 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

theorem ninth : Window 21 1300 1335 2079 := by
  refine scanned (C:=2060) (g:=36) (by decide +kernel) ?_
  iterate 4 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

theorem tenth : Window 21 2079 2114 3314 := by
  refine scanned (C:=3307) (g:=36) (by decide +kernel) ?_
  iterate 4 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

theorem eleventh : Window 21 3314 3349 5272 := by
  refine scanned (C:=5284) (g:=36) (by decide +kernel) ?_
  iterate 5 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

theorem twelfth : Window 21 5272 5307 8375 := by
  refine scanned (C:=8419) (g:=36) (by decide +kernel) ?_
  iterate 6 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

theorem thirteenth : Window 21 8375 8410 13293 := by
  refine scanned (C:=13387) (g:=36) (by decide +kernel) ?_
  iterate 6 all_goals apply TwoRuns.NoPattern.join
  all_goals apply TwoRuns.NoPattern.of_part
  all_goals decide +kernel

end Window
end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
