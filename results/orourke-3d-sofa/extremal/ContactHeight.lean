import ChordHole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OrourkeSofa

/-- A rational endpoint contact satisfying the first-order budget, the
second-order necessary inequality, and both closed endpoint-coordinate bounds. -/
theorem bridge_contact_endpoint_sample_data :
    (7/10 : ℝ) = (7/6)*(3/5) ∧
    (259/859 : ℝ) = (7000/2577)*(111/1000) ∧
    (7/6 : ℝ)+(7000/2577)<4 ∧
    (711/1000 : ℝ) ≥ 3/10 ∧
    (7/6 : ℝ)+(7000/2577)
        -2*(-1000/259)*((7/10)^2+(259/859)^2)
        -2*(-1000/259)^3*(7/10)^2*(259/859)^2
        +(-1000/259)^2*((7/6)*(259/859)^2+(7000/2577)*(7/10)^2
          -4*((7/10)^2+(259/859)^2))
        =566153701/2020318178 ∧
    (566153701/2020318178 : ℝ)>0 ∧
    (7/10 : ℝ)*(1-(111/1000)*(-1000/259))=1 ∧
    (1 : ℝ)-(259/859)+(3/5)*(-1000/259)*(259/859)=0 := by
  norm_num

/-- Chord lengths squared and horizontal distances squared from the corner
(x,z)=(0,0) to their projected midpoints in the endpoint sample. -/
theorem bridge_contact_endpoint_sample_geometry :
    (16+(7/10 : ℝ)^2+(259/859)^2) = 1223473869/73788100 ∧
    1+(4+111/1000)^2+(1-259/859)^2 = 13568306759801/737881000000 ∧
    (1-7/10 : ℝ)^2+(4+3/5)^2+1 = 89/4 ∧
    (4+3/5+111/1000 : ℝ)^2 = 22193521/1000000 ∧
    (7/20 : ℝ)^2+(1-259/1718)^2 = 249024269/295152400 ∧
    (1/2 : ℝ)^2+((1-259/859)/2)^2 = 1097881/2951524 ∧
    (17/20 : ℝ)^2+(1/2 : ℝ)^2 = 389/400 ∧
    (1 : ℝ)^2 = 1 := by
  repeat' apply And.intro
  all_goals norm_num

/-- The squared long-chord ball radius is monotone for diameters at least four. -/
theorem contact_chord_radius_sq_mono (D T : ℝ)
    (hD : 4 ≤ D) (hDT : D ≤ T) :
    (3*D/8-1)^2 ≤ (3*T/8-1)^2 := by
  apply (sq_le_sq₀ (by linarith) (by linarith)).2
  linarith

/-- At this exact necessary contact, the corner is outside all four full
three-dimensional chord balls, so changing the horizontal slice height cannot
make these four balls alone cover that corner. -/
theorem bridge_contact_endpoint_sample_corner_outside_full_balls :
    (249024269/295152400 : ℝ) >
      (3*Real.sqrt (16+(7/10)^2+(259/859)^2)/8-1)^2 ∧
    (1097881/2951524 : ℝ) >
      (3*Real.sqrt (1+(4+111/1000)^2+(1-259/859)^2)/8-1)^2 ∧
    (389/400 : ℝ) >
      (3*Real.sqrt (89/4)/8-1)^2 ∧
    (1 : ℝ) >
      (3*Real.sqrt (22193521/1000000)/8-1)^2 := by
  have h1lo : (4 : ℝ) < Real.sqrt (16+(7/10)^2+(259/859)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h1hi : Real.sqrt (16+(7/10)^2+(259/859)^2) < 41/10 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have h2lo : (4 : ℝ) < Real.sqrt (1+(4+111/1000)^2+(1-259/859)^2) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h2hi : Real.sqrt (1+(4+111/1000)^2+(1-259/859)^2) < 429/100 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have h3lo : (4 : ℝ) < Real.sqrt (89/4) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h3hi : Real.sqrt (89/4) < 118/25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have h4lo : (4 : ℝ) < Real.sqrt (22193521/1000000) := by
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have h4hi : Real.sqrt (22193521/1000000) < 118/25 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hr1 := contact_chord_radius_sq_mono
    (Real.sqrt (16+(7/10)^2+(259/859)^2)) (41/10)
    (by linarith [h1lo]) (by linarith [h1hi])
  have hr2 := contact_chord_radius_sq_mono
    (Real.sqrt (1+(4+111/1000)^2+(1-259/859)^2)) (429/100)
    (by linarith [h2lo]) (by linarith [h2hi])
  have hr3 := contact_chord_radius_sq_mono (Real.sqrt (89/4)) (118/25)
    (by linarith [h3lo]) (by linarith [h3hi])
  have hr4 := contact_chord_radius_sq_mono
    (Real.sqrt (22193521/1000000)) (118/25)
    (by linarith [h4lo]) (by linarith [h4hi])
  constructor
  · have hdist : (249024269/295152400 : ℝ) > 1849/6400 := by norm_num
    nlinarith [hr1]
  constructor
  · have hdist : (1097881/2951524 : ℝ) > 237169/640000 := by norm_num
    nlinarith [hr2]
  constructor
  · have hdist : (389/400 : ℝ) > 5929/10000 := by norm_num
    nlinarith [hr3]
  · have hdist : (1 : ℝ) > 5929/10000 := by norm_num
    nlinarith [hr4]

/-- The vertical material line through the corner stays outside all four
full chord balls at every height. -/
theorem bridge_contact_endpoint_sample_vertical_corner_gap (height : ℝ) :
    (249024269/295152400 : ℝ)+(height-3)^2 >
      (3*Real.sqrt (16+(7/10)^2+(259/859)^2)/8-1)^2 ∧
    (1097881/2951524 : ℝ)+(height-6111/2000)^2 >
      (3*Real.sqrt (1+(4+111/1000)^2+(1-259/859)^2)/8-1)^2 ∧
    (389/400 : ℝ)+(height-27/10)^2 >
      (3*Real.sqrt (89/4)/8-1)^2 ∧
    (1 : ℝ)+(height-5511/2000)^2 >
      (3*Real.sqrt (22193521/1000000)/8-1)^2 := by
  have h := bridge_contact_endpoint_sample_corner_outside_full_balls
  refine ⟨?_,?_,?_,?_⟩ <;>
    nlinarith [h.1,h.2.1,h.2.2.1,h.2.2.2,
      sq_nonneg (height-3), sq_nonneg (height-6111/2000),
      sq_nonneg (height-27/10), sq_nonneg (height-5511/2000)]


noncomputable def endpointPSChordLengthSquared : ℝ :=
  13568306759801/737881000000

noncomputable def endpointPSParallelSquared : ℝ :=
  30037714634671750637153/2355716649465581572000000

noncomputable def endpointPSPerpendicularSquared : ℝ :=
  289164680000/798135691753

/-- At height three the endpoint corner lies strictly inside the inner
ellipsoid of the padded `ps` chord ball. -/
theorem bridge_contact_endpoint_sample_ps_inner_ellipsoid_margin :
    endpointPSParallelSquared /
        (17*Real.sqrt endpointPSChordLengthSquared/40-1)^2
      + endpointPSPerpendicularSquared /
        (3*Real.sqrt endpointPSChordLengthSquared/8-1)^2 < 1 := by
  let D : ℝ := Real.sqrt endpointPSChordLengthSquared
  let A : ℝ := 17*D/40-1
  let B : ℝ := 3*D/8-1
  have hDlo : (428814/100000 : ℝ) < D := by
    dsimp [D,endpointPSChordLengthSquared]
    apply (Real.lt_sqrt (by norm_num)).2
    norm_num
  have hDhi : D < (428815/100000 : ℝ) := by
    dsimp [D,endpointPSChordLengthSquared]
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).2
    norm_num
  have hAlo : (1644919/2000000 : ℝ) ≤ A := by
    dsimp [A]
    linarith
  have hBlo : (243221/400000 : ℝ) ≤ B := by
    dsimp [B]
    linarith
  have hApos : 0 < A := by linarith [hAlo]
  have hBpos : 0 < B := by linarith [hBlo]
  have hAloPos : (0 : ℝ) < 1644919/2000000 := by norm_num
  have hBloPos : (0 : ℝ) < 243221/400000 := by norm_num
  have hA2 : (1644919/2000000 : ℝ)^2 ≤ A^2 :=
    (sq_le_sq₀ hAloPos.le hApos.le).2 hAlo
  have hB2 : (243221/400000 : ℝ)^2 ≤ B^2 :=
    (sq_le_sq₀ hBloPos.le hBpos.le).2 hBlo
  have hPnonneg : 0 ≤ endpointPSParallelSquared := by
    norm_num [endpointPSParallelSquared]
  have hQnonneg : 0 ≤ endpointPSPerpendicularSquared := by
    norm_num [endpointPSPerpendicularSquared]
  have hPdiv : endpointPSParallelSquared/A^2 ≤
      endpointPSParallelSquared/(1644919/2000000 : ℝ)^2 :=
    div_le_div_of_nonneg_left hPnonneg (by positivity) hA2
  have hQdiv : endpointPSPerpendicularSquared/B^2 ≤
      endpointPSPerpendicularSquared/(243221/400000 : ℝ)^2 :=
    div_le_div_of_nonneg_left hQnonneg (by positivity) hB2
  have hbound : endpointPSParallelSquared/(1644919/2000000 : ℝ)^2
        + endpointPSPerpendicularSquared/(243221/400000 : ℝ)^2 < 1 := by
    norm_num [endpointPSParallelSquared,endpointPSPerpendicularSquared]
  change endpointPSParallelSquared/A^2+
    endpointPSPerpendicularSquared/B^2 < 1
  exact (add_le_add hPdiv hQdiv).trans_lt hbound

end OrourkeSofa
