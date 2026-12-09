import ChordHole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OrourkeSofa

/-- If a unit axis has vertical component at least 7/9, the two perpendicular
horizontal unit-wall contacts have combined axial cost at least 9/2. -/
theorem transverse_unit_contact_cost_lower_bound
    (wx wy wz : ℝ) (hunit : wx^2+wy^2+wz^2=1)
    (hvertical : (7/9 : ℝ)^2 ≤ wy^2)
    (hx : wx ≠ 0) (hz : wz ≠ 0) :
    9/2 ≤ 1/|wx|+1/|wz| := by
  let a : ℝ := |wx|
  let b : ℝ := |wz|
  have ha : 0 < a := by dsimp [a]; exact abs_pos.mpr hx
  have hb : 0 < b := by dsimp [b]; exact abs_pos.mpr hz
  have haSq : a^2=wx^2 := by dsimp [a]; exact sq_abs wx
  have hbSq : b^2=wz^2 := by dsimp [b]; exact sq_abs wz
  have htrans : wx^2+wz^2 ≤ 32/81 := by nlinarith [hunit,hvertical]
  have hsumSq : (a+b)^2 ≤ (8/9)^2 := by
    nlinarith [htrans,haSq,hbSq,sq_nonneg (a-b)]
  have hsum : a+b ≤ 8/9 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).1 hsumSq
  have hcross : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have hrecip : 4/(a+b) ≤ 1/a+1/b := by
    apply (div_le_iff₀ (add_pos ha hb)).2
    field_simp [ne_of_gt ha,ne_of_gt hb]
    nlinarith [hcross]
  have hbase : 9/2 ≤ 4/(a+b) := by
    apply (le_div_iff₀ (add_pos ha hb)).2
    nlinarith [hsum]
  simpa [a,b] using hbase.trans hrecip

/-- A path of ordinary contacts that uses both disjoint transverse unit-wall
contacts from one opposite-wing pair must include a third ordinary edge. Under
the short-chain inclination budget, such a path costs too much. -/
theorem endpoint_contact_pair_path_cost_conflict
    (wx wy wz m connectorCost : ℝ)
    (hunit : wx^2+wy^2+wz^2=1)
    (hvertical : (7/9 : ℝ)^2 ≤ wy^2)
    (hx : wx ≠ 0) (hz : wz ≠ 0)
    (hm : 7/9 ≤ m)
    (hconnector : 1 ≤ connectorCost)
    (hbudget : 1/|wx|+1/|wz|+connectorCost ≤ 4/m) :
    False := by
  have hpair := transverse_unit_contact_cost_lower_bound wx wy wz hunit hvertical hx hz
  have hmPos : 0 < m := by linarith
  have hbudget' : 4/m ≤ 36/7 := by
    apply (div_le_iff₀ hmPos).2
    nlinarith [hm]
  have hcost : 11/2 ≤ 1/|wx|+1/|wz|+connectorCost := by linarith
  have hgap : (36/7 : ℝ) < 11/2 := by norm_num
  linarith

end OrourkeSofa
