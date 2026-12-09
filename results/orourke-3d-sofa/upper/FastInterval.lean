import NoFloorSupport
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

namespace OrourkeSofa

/-- C++ signed truncating quotient plus the negative-remainder correction is
exact floor division for every positive denominator. The fast interval header
uses this same expression after proving the wide numerator fits `int64_t`. -/
theorem cxx_truncating_floor_rounding_exact (numerator denominator : ℤ)
    (hdenominator : 0<denominator) :
    numerator.tdiv denominator -
      (if numerator.tmod denominator < 0 then 1 else 0) = numerator/denominator := by
  by_cases hcase : 0≤numerator ∨ denominator∣numerator
  · have hrem : 0≤numerator.tmod denominator := by
      rcases hcase with hnonneg|hdiv
      · exact Int.tmod_nonneg denominator hnonneg
      · rw [Int.tmod_eq_zero_of_dvd hdiv]
    rw [Int.tdiv_eq_ediv]
    simp [hcase,hrem]
  · have hnegative : numerator<0 := by omega
    have hremLow : 0≤numerator%denominator :=
      Int.emod_nonneg _ (ne_of_gt hdenominator)
    have hremHigh : numerator%denominator<denominator :=
      Int.emod_lt_of_pos _ hdenominator
    have hnatAbs : (denominator.natAbs:ℤ)=denominator :=
      Int.natAbs_of_nonneg hdenominator.le
    have htmod : numerator.tmod denominator=numerator%denominator-denominator := by
      rw [Int.tmod_eq_emod]
      simp [hcase,hnatAbs]
    have hmodNegative : numerator.tmod denominator<0 := by
      rw [htmod]
      omega
    have htdiv : numerator.tdiv denominator=numerator/denominator+1 := by
      rw [Int.tdiv_eq_ediv]
      simp [hcase,Int.sign_eq_one_of_pos hdenominator]
    rw [htdiv]
    simp [hmodNegative]

/-- The corresponding positive-remainder correction is exact ceiling
division, expressed as the negative of floor division of the opposite value. -/
theorem cxx_truncating_ceil_rounding_exact (numerator denominator : ℤ)
    (hdenominator : 0<denominator) :
    numerator.tdiv denominator +
      (if numerator.tmod denominator > 0 then 1 else 0) =
        -((-numerator)/denominator) := by
  have hfloor := cxx_truncating_floor_rounding_exact (-numerator) denominator hdenominator
  by_cases hrem : numerator.tmod denominator>0
  · simp [hrem] at hfloor ⊢
    linarith
  · simp [hrem] at hfloor ⊢
    linarith

/-- The fast-path cast guard makes `Int64.ofInt` preserve the wide integer. -/
theorem cxx_int64_narrowing_exact (value : ℤ)
    (hlo : Int64.minValue.toInt≤value)
    (hhi : value≤Int64.maxValue.toInt) :
    (Int64.ofInt value).toInt=value := by
  rw [Int64.toInt_ofInt]
  have hlo' : -(2^63:ℤ)≤value := by
    simpa [Int64.toInt_minValue] using hlo
  have hhi' : value<(2^63:ℤ) := by
    rw [Int64.toInt_maxValue] at hhi
    omega
  apply Int.bmod_eq_of_le
  · simpa [Int64.size] using hlo'
  · simpa [Int64.size] using hhi'

end OrourkeSofa
