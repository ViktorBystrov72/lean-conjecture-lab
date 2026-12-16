import RemoteOneBend

/-!
# How much volume can lie at the front of a family of rays?

Compare a truncated shadow to its translate. Only the box faces
exposed by the translation can pay for the lost volume.
-/

namespace OrourkeSofa.Remote.RayCut

open Set Matrix MeasureTheory Visibility Octants
noncomputable section

variable {B Q : Set P} {a : ℝ} {k l u : P}

def cost (d b : P) : ℝ :=
  |d 0| * b 1 * b 2 + |d 1| * b 0 * b 2 + |d 2| * b 0 * b 1

theorem compact (c : IsCompact B) (d : P) : IsCompact (recenter B d) :=
  c.image (continuous_id.sub continuous_const)

theorem backwards (c : IsCompact B) (d : P) :
    vol (B \ recenter B d) = vol (recenter B d \ B) := by
  have m := compact c d
  change volume.real (B \ recenter B d) = volume.real (recenter B d \ B)
  rw [measureReal_sdiff' m.measurableSet c.measure_ne_top m.measure_ne_top,
    measureReal_sdiff' c.measurableSet m.measure_ne_top c.measure_ne_top,
    union_comm,show volume.real (recenter B d) = volume.real B from recenter_vol _ _]

theorem overlap (h : l ≤ u) (d : P) :
    vol (Icc l u \ recenter (Icc l u) d) ≤ cost d (u-l) := by
  let s := fun i => max (l i) (l i-d i)
  let t := fun i => min (u i) (u i-d i)
  have left : Icc s t ⊆ Icc l u := fun _ a =>
    ⟨fun i => (le_max_left _ _).trans (a.1 i),fun i => (a.2 i).trans (min_le_left _ _)⟩
  have right : Icc s t ⊆ recenter (Icc l u) d := by
    intro p a
    refine ⟨p+d,⟨fun i => ?_,fun i => ?_⟩,add_sub_cancel_right _ _⟩
    · exact (sub_le_iff_le_add.mp ((le_max_right _ _).trans (a.1 i)))
    · exact le_sub_iff_add_le.mp ((a.2 i).trans (min_le_right _ _))
  have mono : vol (Icc l u \ recenter (Icc l u) d) ≤ vol (Icc l u \ Icc s t) :=
    measureReal_mono (sdiff_subset_sdiff (Subset.refl _) right)
      (measure_ne_top_of_subset sdiff_subset isCompact_Icc.measure_ne_top)
  apply mono.trans
  change volume.real (Icc l u \ Icc s t) ≤ _
  rw [measureReal_sdiff left measurableSet_Icc isCompact_Icc.measure_ne_top]
  unfold Measure.real
  rw [Real.volume_Icc_pi_toReal h]
  let b := u-l
  have pos (i : Fin 3) : 0 ≤ b i := sub_nonneg.mpr (h i)
  have e (i : Fin 3) : t i-s i = b i - |d i| := by
    simp only [t,s,b,Pi.sub_apply]
    rcases le_total 0 (d i) with p|p
    · rw [abs_of_nonneg p,min_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos p,min_eq_left (by linarith),max_eq_right (by linarith)]
      ring
  change (∏ i, b i) - _ ≤ cost d b
  simp only [Fin.prod_univ_three,cost]
  have x := pos 0
  have y := pos 1
  have z := pos 2
  by_cases r : s ≤ t
  · rw [Real.volume_Icc_pi_toReal r,Fin.prod_univ_three,e,e,e]
    have b0 : 0 ≤ b 0-|d 0| := by rw [← e]; exact sub_nonneg.mpr (r 0)
    linarith only [mul_nonneg (mul_nonneg (abs_nonneg (d 0)) (abs_nonneg (d 1))) z,
      mul_nonneg (mul_nonneg (abs_nonneg (d 0)) y) (abs_nonneg (d 2)),
      mul_nonneg (mul_nonneg b0 (abs_nonneg (d 1))) (abs_nonneg (d 2))]
  have r' : ∃ i, b i ≤ |d i| := by
    by_contra! bad
    exact r fun i => sub_nonneg.mp (by rw [e]; exact sub_nonneg.mpr (bad i).le)
  have v : 0 ≤ (volume (Icc s t)).toReal := ENNReal.toReal_nonneg
  obtain ⟨i,a⟩ := r'
  have c0 := mul_nonneg (mul_nonneg (abs_nonneg (d 0)) y) z
  have c1 := mul_nonneg (mul_nonneg (abs_nonneg (d 1)) x) z
  have c2 := mul_nonneg (mul_nonneg (abs_nonneg (d 2)) x) y
  fin_cases i
  · change b 0 ≤ |d 0| at a
    linarith only [v,c1,c2,mul_le_mul_of_nonneg_right a (mul_nonneg y z)]
  · change b 1 ≤ |d 1| at a
    linarith only [v,c0,c2,mul_le_mul_of_nonneg_right a (mul_nonneg x z)]
  · change b 2 ≤ |d 2| at a
    linarith only [v,c0,c1,mul_le_mul_of_nonneg_right a (mul_nonneg x y)]

def strip (Q B : Set P) (a : ℝ) (k : P) :=
  (Q ∩ hit k B) \ recenter (Q ∩ hit k B) (a • k)

theorem front {p : P} (b : p ∈ B) (i : p ∈ Q)
    (x : ∀ t : ℝ, a ≤ t → p+t • k ∉ B) : p ∈ strip Q B a k := by
  refine ⟨⟨i,0,le_rfl,by simpa using b⟩,?_⟩
  rintro ⟨q,⟨_,t,h,e⟩,rfl⟩
  exact x (a+t) (le_add_of_nonneg_right h) (by rwa [add_smul,← add_assoc,sub_add_cancel])

theorem bound (h : l ≤ u) (c : IsCompact B) (ha : 0 ≤ a) (k : P) :
    vol (strip (Icc l u) B a k) ≤ cost (a • k) (u-l) := by
  by_cases z : k = 0
  · subst k
    simp [strip,recenter,cost,vol]
  let Q := Icc l u
  have w : IsCompact Q := isCompact_Icc
  have f := w.inter_right (ray_closed c z)
  rw [strip,backwards f]
  apply le_trans _ (overlap h (a • k))
  rw [backwards w]
  refine measureReal_mono ?_ (measure_ne_top_of_subset sdiff_subset (compact w _).measure_ne_top)
  rintro _ ⟨⟨p,⟨i,t,j,b⟩,rfl⟩,n⟩
  refine ⟨⟨p,i,rfl⟩,fun o => n ⟨o,a+t,add_nonneg ha j,?_⟩⟩
  rwa [add_smul,← add_assoc,sub_add_cancel]

#print axioms compact
#print axioms backwards
#print axioms overlap
#print axioms front
#print axioms bound

end
end OrourkeSofa.Remote.RayCut
