module

public import ConjectureLab.CollatzSparseMaskTables
public import ConjectureLab.CollatzSparseWindowArcs

/-!
# Minimum bounds at thirty and one hundred and one valleys

All low sources use the same dyadic cut throughout a proof.
For few low sources we first bound the minimum and then apply
a longer sequence of two-run tests. For many low sources we
restart the tests at each such source and use an affine majorant.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {z p : ℕ}

set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

namespace Window

theorem last_five (k : ℕ) : Allowance 21 1300 (k+10)
    (1335+(2114+(3349+(5307+(8410+geometricCap 13293 k))))) :=
  ninth.prepend (tenth.prepend (eleventh.prepend
    (twelfth.prepend (thirteenth.prepend (Allowance.elementary _ _ k)))))

theorem tail (k : ℕ) : Allowance 21 125 (k+20)
    (130+(206+(325+(515+(843+
      (1335+(2114+(3349+(5307+(8410+geometricCap 13293 k)))))))))) :=
  fourth.prepend (fifth.prepend (sixth.prepend
    (seventh.prepend (eighth.prepend (last_five k)))))

theorem small_initial : Allowance 21 44 30 3000000 :=
  (second.prepend (third.prepend (tail 6))).le (by decide +kernel)

theorem small_final : Allowance 21 28 30 190000 :=
  (first.prepend (second.prepend (third.prepend (tail 4)))).le (by decide +kernel)

theorem small_arcs : Tariff 21 44 18 100 1800 := by
  have a : Tariff 21 44 1 100 1800 := Tariff.flat
    (second.prepend (Allowance.elementary _ _ 0)) (by decide +kernel)
  have b : Tariff 21 44 7 100 1800 := a.extend
    (second.prepend (third.prepend (fourth.prepend
      (fifth.prepend (Allowance.elementary _ _ 0))))) (by decide +kernel)
  have c := seventh.prepend (eighth.prepend
    (ninth.prepend (tenth.prepend (Allowance.elementary _ _ 1))))
  exact b.extend (second.prepend (third.prepend
    (fourth.prepend (fifth.prepend (sixth.prepend c))))) (by decide +kernel)

theorem large_initial : Allowance 21 125 101 1000000000000000000000 :=
  (tail 81).le (by decide +kernel)

theorem large_final : Allowance 21 77 101 205465000000000000000 :=
  (third.prepend (tail 79)).le (by decide +kernel)

theorem large_arcs : Tariff 21 125 92 1000000000000000 300000000000000000 := by
  have a : Tariff 21 125 55 1000000000000000 300000000000000000 :=
    Tariff.flat (Allowance.elementary 21 125 56) (by decide +kernel)
  exact a.extend (tail 73) (by decide +kernel)

end Window

theorem Minimum.thirty (e : Minimum z p) (few : ABC.valleys p z ≤ 30) :
    z < 3145728 := by
  have ratio := Ratio.binary 320
  have hi : z < 2^44 := e.shrink few ratio (e.initial_cap few)
    ⟨630138897,397573379,2878193827,1815938122⟩ (by decide +kernel)
  by_contra! bad
  have lo : 2^21 ≤ z := by omega
  obtain ⟨l,j,_,le,mass,pay⟩ := e.arcs few lo hi
  rcases le_or_gt l 11 with first|many
  · have small : z < 2^28 := by
      by_contra! over
      have d := e.allowance few lo hi Window.small_initial
      exact e.mass_cap few ratio (by decide) over mass le first d
        ⟨301994,190537,5310149,3350331⟩ (by decide +kernel)
    have d := e.allowance few lo small Window.small_final
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨125743,79335,176251,111202⟩ (by decide +kernel)
  have d : oddSteps p z ≤ 34000 :=
    pay.bound le (L:=12) many Window.small_arcs (by decide +kernel)
  exact e.mass_cap few ratio (by decide) bad mass le (R:=30) (by omega) d
    ⟨24727,15601,50508,31867⟩ (by decide +kernel)

theorem no_thirty : ¬Nontrivial 30 := by
  apply proved_floor.by_minimum
  intro z p e few low
  exact (e.thirty few).not_ge low

theorem Minimum.one_hundred_one (e : Minimum z p) (few : ABC.valleys p z ≤ 101) :
    z < 2^71 := by
  have ratio := Ratio.binary 320
  have hi : z < 2^125 := e.shrink few ratio (e.initial_cap few)
    ⟨49373105075258054570781,31150961018190238869556,
      1542828053762850599844815,973416123763726615024561⟩ (by decide +kernel)
  by_contra! bad
  have lo : 2^21 ≤ z := by omega
  obtain ⟨l,j,_,le,mass,pay⟩ := e.arcs few lo hi
  rcases le_or_gt l 8 with first|many
  · have small : z < 2^77 := by
      by_contra! over
      have d := e.allowance few lo hi Window.large_initial
      exact e.mass_cap few ratio (by decide) over mass le first d
        ⟨325919355854421968365,205632218873398596256,
          2484215754218249099654,1567365633627252180645⟩ (by decide +kernel)
    have d := e.allowance few lo small Window.large_final
    exact e.mass_cap few ratio (by decide) bad mass le first d
      ⟨123139092617126647266,77692117359936589403,
        202780263237295321099,127940101513462006853⟩ (by decide +kernel)
  rcases le_or_gt l 23 with mid|last
  · have d : oddSteps p z ≤ 30000000000000000000 :=
      pay.bound le (L:=9) many Window.large_arcs (by decide +kernel)
    exact e.mass_cap few ratio (by decide) bad mass le mid d
      ⟨43497921996957973433,27444133206411171953,
        36143248623210700400,22803850947114245497⟩ (by decide +kernel)
  exact (e.mass_cut few ratio mass le (L:=24) (R:=101) (X:=2^71)
    (by decide) last (by omega)
    ⟨630118245525664765,397560349370386783,
      5464318637170278738,3447601211185766107⟩ (by decide +kernel)).not_ge bad

theorem Verified.no_one_hundred_one (v : Verified (2^71)) : ¬Nontrivial 101 := by
  apply v.by_minimum
  intro z p e few low
  exact (e.one_hundred_one few).not_ge low

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
