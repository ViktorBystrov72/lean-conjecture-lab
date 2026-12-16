module

public import ConjectureLab.CollatzSparseMinimumResidue

/-!
# Certificates for nineteen and ninety-two valleys

The bound below 3145728 is proved in Lean. The implication using
a larger convergence range explicitly takes that premise as an
argument. The results on the size of a minimum need neither premise.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {z p : ℕ}

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

theorem Minimum.nineteen (e : Minimum z p) (few : ABC.valleys p z ≤ 19) :
    z < 3145728 := by
  have ratio := Ratio.binary 320
  have hi : z < 2^30 := e.shrink few ratio (e.initial_cap few)
    ⟨301994,190537,12859999,8113756⟩ (by decide +kernel)
  obtain ⟨l,j,hl,le,mass⟩ := e.mass few e.pos le_rfl hi
  rcases le_or_gt l 2 with first|many
  · have small : z < 2^26 := e.mass_cut few ratio mass le (L:=1) (by decide) hl first
      ⟨301994,190537,478245,301739⟩ (by decide +kernel)
    by_contra! bad
    have large : 200 ≤ z := by omega
    have limit : TwoLimit z 33 := TwoRuns.sound (C:=30) (m:=21) large
      (by omega) bad small (by decide +kernel)
    have d : oddSteps p z ≤ 190000 :=
      e.prefix_cap (k:=17) few large small limit (by decide +kernel)
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨125743,79335,176251,111202⟩ (by decide +kernel)
  rcases le_or_gt l 11 with mid|last
  · exact e.mass_cut few ratio mass le (L:=3) (by decide) many mid
      ⟨125743,79335,176251,111202⟩ (by decide +kernel)
  exact e.mass_cut few ratio mass le (L:=12) (R:=19) (by decide) last (by omega)
    ⟨3647,2301,1054,665⟩ (by decide +kernel)

theorem no_nineteen : ¬Nontrivial 19 := by
  apply proved_floor.by_minimum
  intro z p e few low
  exact (e.nineteen few).not_ge low

theorem Minimum.ninety_two (e : Minimum z p) (few : ABC.valleys p z ≤ 92) :
    z < 2^71 := by
  have ratio := Ratio.binary 320
  have hi : z < 2^85 := e.shrink few ratio (e.initial_cap few)
    ⟨12587715785705330118969,7941964418702608664581,
      12261796429850908150604,7736332199829210068325⟩ (by decide +kernel)
  obtain ⟨l,j,hl,le,mass⟩ := e.mass few e.pos le_rfl hi
  rcases le_or_gt l 2 with first|many
  · have small : z < 2^75 := e.mass_cut few ratio mass le (L:=1) (by decide) hl first
      ⟨325919355854421968365,205632218873398596256,
        528699619091717289464,333572320386860603109⟩ (by decide +kernel)
    by_contra! bad
    have large : 200 ≤ z := by omega
    have d : oddSteps p z ≤ 205465000000000000000 := by
      rcases lt_or_ge z (2^74) with lo|up
      · have limit : TwoLimit z 84 :=
          TwoRuns.sound (C:=50) large bad bad lo (by decide +kernel)
        exact e.prefix_cap (k:=90) few large lo limit (by decide +kernel)
      have limit : TwoLimit z 82 :=
        TwoRuns.sound (C:=50) large up up small (by decide +kernel)
      exact e.prefix_cap (k:=90) few large small limit (by decide +kernel)
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨123139092617126647266,77692117359936589403,
        202780263237295321099,127940101513462006853⟩ (by decide +kernel)
  rcases le_or_gt l 8 with mid|later
  · exact e.mass_cut few ratio mass le (L:=3) (by decide) many mid
      ⟨123139092617126647266,77692117359936589403,
        202780263237295321099,127940101513462006853⟩ (by decide +kernel)
  rcases le_or_gt l 63 with third|last
  · exact e.mass_cut few ratio mass le (L:=9) (by decide) later third
      ⟨7354673373747273033,4640282259296926456,
        14079228501968881301,8883004169223466129⟩ (by decide +kernel)
  exact e.mass_cut few ratio mass le (L:=64) (R:=92) (by decide) last (by omega)
    ⟨102225496,64497107,85137581,53715833⟩ (by decide +kernel)

theorem Verified.no_ninety_two (v : Verified (2^71)) : ¬Nontrivial 92 := by
  apply v.by_minimum
  intro z p e few low
  exact (e.ninety_two few).not_ge low

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
