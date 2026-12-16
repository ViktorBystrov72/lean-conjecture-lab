module

public import ConjectureLab.CollatzSparseWindowSlices

/-!
# A common sequence of two-run tables for 24 and 95 valleys

Both bounds use the floor 2^21 inside the tables. The five
largest tables are shared, and the final tail in each case
uses the elementary geometric bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {z p : ℕ}

set_option maxHeartbeats 320000000
set_option maxRecDepth 20000

namespace Window

theorem first : Window 21 28 30 44 :=
  checked (C:=23) (by decide +kernel)

theorem second : Window 21 44 51 77 :=
  checked (C:=49) (by decide +kernel)

theorem third : Window 21 77 84 125 :=
  checked (C:=110) (by decide +kernel)

theorem fourth : Window 21 125 130 200 := by
  refine slices (C:=200) (by decide +kernel) ?_
  iterate 2 all_goals apply TwoRuns.combine
  all_goals decide +kernel

theorem fifth : Window 21 200 206 319 := by
  refine slices (C:=300) (by decide +kernel) ?_
  iterate 3 all_goals apply TwoRuns.combine
  all_goals decide +kernel

theorem sixth : Window 21 319 325 508 := by
  refine slices (C:=500) (by decide +kernel) ?_
  iterate 5 all_goals apply TwoRuns.combine
  all_goals decide +kernel

theorem seventh : Window 21 508 515 808 := by
  refine slices (C:=800) (by decide +kernel) ?_
  iterate 6 all_goals apply TwoRuns.combine
  all_goals decide +kernel

theorem common (k : ℕ) : Allowance 21 77 (k+10)
    (84+(130+(206+(325+(515+geometricCap 808 k))))) :=
  third.prepend (fourth.prepend (fifth.prepend
    (sixth.prepend (seventh.prepend (Allowance.elementary _ _ k)))))

theorem short : Allowance 21 28 24 190000 :=
  (first.prepend (second.prepend (common 10))).le (by decide +kernel)

theorem long : Allowance 21 77 95 205465000000000000000 :=
  (common 85).le (by decide +kernel)

end Window

theorem Minimum.twenty_four (e : Minimum z p) (few : ABC.valleys p z ≤ 24) :
    z < 3145728 := by
  have ratio := Ratio.binary 320
  have hi : z < 2^32 := e.shrink few ratio (e.initial_cap few)
    ⟨102225496,64497107,85137581,53715833⟩ (by decide +kernel)
  obtain ⟨l,j,hl,le,mass⟩ := e.mass few e.pos le_rfl hi
  rcases le_or_gt l 11 with first|last
  · have small : z < 2^28 := e.mass_cut few ratio mass le (L:=1) (by decide) hl first
      ⟨301994,190537,5310149,3350331⟩ (by decide +kernel)
    by_contra! bad
    have d := e.allowance few (by omega) small Window.short
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨125743,79335,176251,111202⟩ (by decide +kernel)
  exact e.mass_cut few ratio mass le (L:=12) (R:=24) (by decide) last (by omega)
    ⟨24727,15601,25781,16266⟩ (by decide +kernel)

theorem no_twenty_four : ¬Nontrivial 24 := by
  apply proved_floor.by_minimum
  intro z p e few low
  exact (e.twenty_four few).not_ge low

theorem Minimum.ninety_five (e : Minimum z p) (few : ABC.valleys p z ≤ 95) :
    z < 2^71 := by
  have ratio := Ratio.binary 320
  have firstCap : z < 2^88 := e.shrink few ratio (e.initial_cap few)
    ⟨49373105075258054570781,31150961018190238869556,
      61634901505108962721385,38887293218019448937881⟩ (by decide +kernel)
  have hi : z < 2^85 := e.shrink few ratio firstCap
    ⟨325919355854421968365,205632218873398596256,
      2484215754218249099654,1567365633627252180645⟩ (by decide +kernel)
  obtain ⟨l,j,hl,le,mass⟩ := e.mass few e.pos le_rfl hi
  rcases le_or_gt l 8 with first|many
  · have small : z < 2^77 := e.mass_cut few ratio mass le (L:=1) (by decide) hl first
      ⟨325919355854421968365,205632218873398596256,
        2484215754218249099654,1567365633627252180645⟩ (by decide +kernel)
    by_contra! bad
    have d := e.allowance few (by omega) small Window.long
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨123139092617126647266,77692117359936589403,
        202780263237295321099,127940101513462006853⟩ (by decide +kernel)
  rcases le_or_gt l 23 with mid|last
  · exact e.mass_cut few ratio mass le (L:=9) (by decide) many mid
      ⟨43497921996957973433,27444133206411171953,
        36143248623210700400,22803850947114245497⟩ (by decide +kernel)
  exact e.mass_cut few ratio mass le (L:=24) (R:=95) (by decide) last (by omega)
    ⟨58522654907419287,36923684239085495,
      9881527843552324,6234549927241963⟩ (by decide +kernel)

theorem Verified.no_ninety_five (v : Verified (2^71)) : ¬Nontrivial 95 := by
  apply v.by_minimum
  intro z p e few low
  exact (e.ninety_five few).not_ge low

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
