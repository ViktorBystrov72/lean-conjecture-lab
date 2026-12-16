import RemoteBrunn
import RemoteSlices
import RemoteLayers

/-!
# Planar Brunn–Minkowski for the two level-set comparisons

Lift each compact set to a prism of height the square root of
its area. The three-dimensional inequality gives concavity of
square root area. Inner regularity handles measurable level sets.
-/

namespace OrourkeSofa.Remote.PlaneSum

open Set MeasureTheory Slices Modulus Limit Distant
open scoped Pointwise
noncomputable section

variable {A B C : Set Plane} {a b t : ℝ}

def area (A : Set Plane) : ℝ := volume.real A

def prism (A : Set Plane) (t : ℝ) : Set P :=
  {p | p 0 ∈ Icc 0 t ∧ (p 1,p 2) ∈ A}

theorem compact (c : IsCompact A) (t : ℝ) : IsCompact (prism A t) := by
  let f := fun x : ℝ × Plane => ![x.1,x.2.1,x.2.2]
  have e : prism A t = f '' (Icc 0 t ×ˢ A) := by
    ext p
    constructor
    · intro h
      refine ⟨(p 0,p 1,p 2),h,?_⟩
      ext i
      fin_cases i <;> rfl
    rintro ⟨⟨x,y,z⟩,h,rfl⟩
    exact h
  rw [e]
  exact (isCompact_Icc.prod c).image (by unfold f; fun_prop)

theorem size (c : IsCompact A) (h : 0 ≤ t) :
    vol (prism A t) = t*area A := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let f := @MeasurableEquiv.finTwoArrow ℝ _
  have i : prism A t = e ⁻¹' (Icc 0 t ×ˢ (f ⁻¹' A)) := by rfl
  have w := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).measure_preimage
    (measurableSet_Icc.prod (c.measurableSet.preimage f.measurable) :
      MeasurableSet (Icc 0 t ×ˢ (f ⁻¹' A))).nullMeasurableSet
  rw [vol,i,w,Measure.volume_eq_prod,Measure.prod_prod,
    (volume_preserving_finTwoArrow ℝ).measure_preimage c.measurableSet.nullMeasurableSet,
    Real.volume_Icc,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_ofReal h]
  rfl

def contains (A B C : Set Plane) :=
  ∀ v ∈ A, ∀ w ∈ B, ((v.1+w.1)/2, (v.2+w.2)/2) ∈ C

theorem prism_sum (h : contains A B C) (a b : ℝ) :
    prism A a + prism B b ⊆ copyAt 2 (prism C ((a+b)/2)) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hp
  refine ⟨(2:ℝ)⁻¹ • (x+y),⟨?_,?_⟩,smul_inv_smul₀ (by norm_num) _⟩
  · simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,mem_Icc]
    constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  · simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_inv_mul] using
      h _ hx.2 _ hy.2

theorem cube_prism (c : IsCompact A) (ha : 0 ≤ a) (e : a^2 = area A) :
    root (vol (prism A a)) = a := by
  have q : root (vol (prism A a))^3 = a^3 := by
    rw [cube (BoxSum.nonneg _),size c ha,← e]
    ring
  exact le_antisymm (Modulus.compare (BoxSum.pos (BoxSum.nonneg _)) q.le)
    (Modulus.compare ha q.ge)

theorem nonneg (A : Set Plane) : 0 ≤ area A := ENNReal.toReal_nonneg

theorem present (h : A.Nonempty) (ha : 0 ≤ a) : (prism A a).Nonempty := by
  obtain ⟨⟨x,y⟩,i⟩ := h
  exact ⟨![0,x,y],⟨le_rfl,ha⟩,i⟩

theorem midpoint (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (x : A.Nonempty) (y : B.Nonempty) (h : contains A B C) :
    (Real.sqrt (area A)+Real.sqrt (area B))^2 ≤ 4*area C := by
  let a := Real.sqrt (area A)
  let b := Real.sqrt (area B)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have u := compact c a
  have v := compact d b
  have p : 0 ≤ (a+b)/2 := by positivity
  have t := Brunn.inequality u v (present x ha) (present y hb)
  rw [cube_prism c ha (Real.sq_sqrt (nonneg A)),cube_prism d hb (Real.sq_sqrt (nonneg B))] at t
  have k := pow_le_pow_left₀ (add_nonneg ha hb) t 3
  rw [cube (BoxSum.nonneg _)] at k
  have j := k.trans (Grow.mono (prism_sum h a b) (copy_compact (compact e _) 2))
  rw [copy_volume (compact e _) (by norm_num),size e p] at j
  change (a+b)^2 ≤ _
  rcases (add_nonneg ha hb).eq_or_lt with z|z
  · rw [← z]
    linarith [nonneg C]
  exact le_of_mul_le_mul_left (by linarith only [j] : (a+b)*(a+b)^2 ≤ (a+b)*(4*area C)) z

theorem product (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (h : contains A B C) : area A * area B ≤ (area C)^2 := by
  rcases A.eq_empty_or_nonempty with z|x
  · rw [z]
    simp [area]
  rcases B.eq_empty_or_nonempty with z|y
  · rw [z]
    simp [area]
  have b : Real.sqrt (area A)*Real.sqrt (area B) ≤ area C := by
    linarith [midpoint c d e x y h,sq_nonneg (Real.sqrt (area A)-Real.sqrt (area B))]
  have w := pow_le_pow_left₀ (by positivity) b 2
  rwa [mul_pow,Real.sq_sqrt (nonneg A),Real.sq_sqrt (nonneg B)] at w

theorem half_difference {E : Set Plane} (meas : MeasurableSet E) (c : IsCompact C)
    (h : ∀ v ∈ E, ∀ w ∈ E, ((v.1-w.1)/2, (v.2-w.2)/2) ∈ C) : volume E ≤ volume C := by
  by_contra! bad
  obtain ⟨K,i,k,u⟩ := meas.exists_lt_isCompact bad
  let F := fun x : Plane => -x
  have n : IsCompact (F ⁻¹' K) := by
    have e : F ⁻¹' K = F '' K := by
      ext x
      constructor
      · exact fun a => ⟨-x,a,neg_neg x⟩
      rintro ⟨y,j,rfl⟩
      simpa [F] using j
    rw [e]
    exact k.image continuous_neg
  have sub : contains K (F ⁻¹' K) C := by
    intro v hv w hw
    simpa [F] using h v (i hv) (-w) (i hw)
  have t := product k n c sub
  have eq : area (F ⁻¹' K) = area K := by
    unfold area Measure.real
    have r : MeasurePreserving (fun y : ℝ => -y) volume volume := by
      refine ⟨measurable_neg, ?_⟩
      simpa using Real.smul_map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    have m : MeasurePreserving F volume volume := r.prod r
    rw [m.measure_preimage k.measurableSet.nullMeasurableSet]
  rw [eq,← sq] at t
  have m : area C < area K := (ENNReal.toReal_lt_toReal c.measure_ne_top k.measure_ne_top).mpr u
  exact t.not_gt (pow_lt_pow_left₀ m (nonneg C) (by decide))

theorem pair {L M : ℝ} (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (h : contains A B C) (hl : 0 < L) (x : area A ≤ L) (y : area B ≤ L)
    (z : area C ≤ M) :
    (area A+area B)/2 ≤ M+(L-M)^2/(2*L) :=
  RemoteLayers.symmetric_pair _ _ L M hl x y
    ((product c d e h).trans (pow_le_pow_left₀ (nonneg C) z 2))

theorem compressed_product (c : IsCompact A) (d : IsCompact B) (e : IsCompact C)
    (h : contains A B C) (l : (a+b)/2 ≤ t) :
    area (compressed A a) * area (compressed B b) ≤ area (compressed C t)^2 :=
  product (compressed_compact c _) (compressed_compact d _) (compressed_compact e _)
    (compressed_midpoint h l)

#print axioms compact
#print axioms size
#print axioms prism_sum
#print axioms cube_prism
#print axioms nonneg
#print axioms present
#print axioms midpoint
#print axioms product
#print axioms half_difference
#print axioms pair
#print axioms compressed_product

end
end OrourkeSofa.Remote.PlaneSum
