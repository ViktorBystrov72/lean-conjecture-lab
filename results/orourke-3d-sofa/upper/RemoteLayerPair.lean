import RemotePlaneSum

/-!
# Two levels on opposite sides of the one-window threshold

A signed strip on mixed half-differences cancels the unknown translation
of the marked walls. The square-root area comparison gives a bound on
the sum, including the case where one of the levels is empty.
-/

namespace OrourkeSofa.Remote.LayerPair

open Set MeasureTheory Slices PlaneSum
noncomputable section

variable {x y L M : ℝ} {A B C : Set Plane}

/-- The low level uses the full outer interval. The high level pays
for the missing middle. In particular the sign of a-d is fixed. -/
theorem strip {F G a d b c t u γ R : ℝ} (pos : 0 ≤ γ)
    (lo : |F-b| ≤ R+γ*(a-t)) (hi : |G-b| ≤ R+γ*(c-|d-c|-u))
    (pair : 2*c ≤ t+u) : |F-G| ≤ 2*R+γ*(a-d) := by
  have h := abs_sub (F-b) (G-b)
  rw [sub_sub_sub_cancel_right] at h
  have w : a-t+(c-|d-c|-u) ≤ a-d := by linarith [le_abs_self (d-c)]
  linarith [mul_le_mul_of_nonneg_left w pos]

def cap (L M : ℝ) : ℝ :=
  if 4*M ≤ L then L/2 else L+2*M-2*Real.sqrt (L*M)

theorem half (l : 0 ≤ L) (m : 0 ≤ M) : L/2 ≤ cap L M := by
  unfold cap
  split
  · exact le_rfl
  rw [Real.sqrt_mul l]
  linarith [Real.sq_sqrt l,Real.sq_sqrt m,sq_nonneg (Real.sqrt L-2*Real.sqrt M)]

theorem roots (a : 0 ≤ x) (b : 0 ≤ y) (r : x ≤ L) (s : y ≤ L) (m : 0 ≤ M)
    (h : (Real.sqrt x+Real.sqrt y)^2 ≤ 4*M) :
    (x+y)/2 ≤ cap L M := by
  have l := a.trans r
  have e := Real.sq_sqrt a
  have f := Real.sq_sqrt b
  have g := Real.sq_sqrt l
  have w := Real.sq_sqrt m
  have p : x+y ≤ (Real.sqrt x+Real.sqrt y)^2 := by
    linarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
  by_cases low : x+y ≤ L
  · exact le_trans (by linarith : (x+y)/2 ≤ L/2) (half l m)
  have q : Real.sqrt L ≤ Real.sqrt x+Real.sqrt y := by
    nlinarith [Real.sqrt_nonneg x,Real.sqrt_nonneg y]
  have u : Real.sqrt x+Real.sqrt y ≤ 2*Real.sqrt M := by
    nlinarith [Real.sqrt_nonneg M]
  have j := pow_le_pow_left₀ (sub_nonneg.mpr q) (sub_le_sub u (le_refl (Real.sqrt L))) 2
  have z := mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt r))
    (sub_nonneg.mpr (Real.sqrt_le_sqrt s))
  rw [cap,ite_eq_right (by linarith : ¬ 4*M ≤ L),Real.sqrt_mul l]
  linarith

theorem compact_pair (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (r : area A ≤ L) (s : area B ≤ L) (t : area C ≤ M)
    (h : contains A B C) : (area A+area B)/2 ≤ cap L M := by
  have l := (nonneg A).trans r
  have m := (nonneg C).trans t
  rcases A.eq_empty_or_nonempty with z|x
  · rw [z]
    have u : area ∅ = 0 := by simp [area]
    linarith [half l m]
  rcases B.eq_empty_or_nonempty with z|y
  · rw [z]
    have u : area ∅ = 0 := by simp [area]
    linarith [half l m]
  exact roots (nonneg A) (nonneg B) r s m (by linarith [midpoint c d e x y h])

theorem reflection (d : IsCompact B) :
    IsCompact ((fun p : Plane => -p) ⁻¹' B) ∧ area ((fun p : Plane => -p) ⁻¹' B) = area B := by
  let f := fun p : Plane => -p
  have w : f ⁻¹' B = f '' B := by
    ext p
    constructor
    · exact fun h => ⟨-p,h,neg_neg p⟩
    rintro ⟨p,h,rfl⟩
    simpa [f] using h
  constructor
  · change IsCompact (f ⁻¹' B)
    rw [w]
    exact d.image continuous_neg
  · have r : MeasurePreserving (fun y : ℝ => -y) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      simpa using Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    have j : MeasurePreserving f volume volume := r.prod r
    unfold area Measure.real
    rw [j.measure_preimage d.measurableSet.nullMeasurableSet]

theorem difference (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (r : area A ≤ L) (s : area B ≤ L) (t : area C ≤ M)
    (h : ∀ v ∈ A, ∀ w ∈ B, ((v.1-w.1)/2,(v.2-w.2)/2) ∈ C) :
    (area A+area B)/2 ≤ cap L M := by
  obtain ⟨n,z⟩ := reflection d
  have i : contains A ((fun p : Plane => -p) ⁻¹' B) C := by
    intro v hv w hw
    simpa [sub_eq_add_neg] using h v hv (-w) hw
  have b := compact_pair c n e r (z.le.trans s) t i
  rwa [z] at b

theorem inner {u : ℝ} (a : MeasurableSet A) (q : volume A ≠ ⊤) (lt : u < area A) :
    ∃ K ⊆ A, IsCompact K ∧ u < area K := by
  rcases lt_or_ge u 0 with g|g
  · exact ⟨∅,empty_subset _,isCompact_empty,by simpa [area] using g⟩
  have h : ENNReal.ofReal u < volume A := by
    exact (ENNReal.ofReal_lt_iff_lt_toReal g q).mpr lt
  obtain ⟨K,i,c,v⟩ := a.exists_lt_isCompact h
  exact ⟨K,i,c,(ENNReal.ofReal_lt_iff_lt_toReal g c.measure_ne_top).mp v⟩

theorem measurable_pair (c : MeasurableSet A) (d : MeasurableSet B) (e : IsCompact C)
    (a : volume A ≠ ⊤) (b : volume B ≠ ⊤)
    (r : area A ≤ L) (s : area B ≤ L) (t : area C ≤ M)
    (h : ∀ v ∈ A, ∀ w ∈ B, ((v.1-w.1)/2,(v.2-w.2)/2) ∈ C) :
    (area A+area B)/2 ≤ cap L M := by
  by_contra! bad
  obtain ⟨K,i,k,x⟩ := inner (u := 2*cap L M-area B) c a (by linarith)
  obtain ⟨H,j,l,y⟩ := inner (u := 2*cap L M-area K) d b (by linarith)
  have u : area K ≤ area A := measureReal_mono i a
  have v : area H ≤ area B := measureReal_mono j b
  have p := difference k l e (u.trans r) (v.trans s) t
    (fun z hz w hw => h z (i hz) w (j hw))
  linarith

theorem full (l : 0 ≤ L) : cap L L = L := by
  unfold cap
  split
  · linarith
  rw [← sq,Real.sqrt_sq l]
  ring

theorem clipped (r : x ≤ L) (s : y ≤ L) (l : 0 ≤ L)
    (p : (x+y)/2 ≤ cap L M) : (x+y)/2 ≤ cap L (min L M) := by
  rcases le_total L M with h|h
  · rw [min_eq_left h,full l]
    linarith
  rwa [min_eq_right h]

theorem round {z : ℝ} (c : L < 4*M) (h : z^2 ≤ L*M) :
    cap L M ≤ L+2*M-2*z := by
  rw [cap,ite_eq_right c.not_ge]
  have w : z ≤ Real.sqrt (L*M) := by
    nlinarith [Real.sqrt_nonneg (L*M),Real.sq_sqrt ((sq_nonneg z).trans h)]
  linarith

#print axioms strip
#print axioms half
#print axioms roots
#print axioms compact_pair
#print axioms reflection
#print axioms difference
#print axioms inner
#print axioms measurable_pair
#print axioms full
#print axioms clipped
#print axioms round

end
end OrourkeSofa.Remote.LayerPair
