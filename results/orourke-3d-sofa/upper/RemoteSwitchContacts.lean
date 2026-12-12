import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A necessary contact for losing short turns at a transfer

The index space P can consist of all ordered triples of material points.
The two functions X and Y are the coordinate differences in one gate.
D and E are their signed transverse differences for an axial rotation.
-/

open Set Filter Topology

namespace OrourkeSofa.SwitchContacts

noncomputable section

/-- A component of a rotation through twice the arctangent of t. -/
def spin (t x d : ℝ) := ((1-t^2)*x+2*t*d)/(1+t^2)

@[simp] lemma spin_zero (x d : ℝ) : spin 0 x d = x := by simp [spin]

lemma spin_isometry (t x d : ℝ) :
    spin t x d ^ 2 + spin t d (-x) ^ 2 = x^2+d^2 := by
  have hp : 0 < 1+t^2 := by linarith [sq_nonneg t]
  unfold spin
  field_simp
  ring

lemma spin_safe {t x d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ≤ 1) (hd : d ≤ 0) :
    spin t x d ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := ht
  have hp : 0 < 1+t^2 := by linarith [sq_nonneg t]
  rw [spin,div_le_iff₀ hp]
  have p : 0 ≤ 1-t^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hx p,mul_nonpos_of_nonneg_of_nonpos h₀ hd,sq_nonneg t]

variable {Ω P : Type*} [TopologicalSpace Ω] [TopologicalSpace P] [CompactSpace P]

/-- The two gate differences along the selected sense of rotation. -/
def along (X D : Ω × P → ℝ) (z : (Ω × ℝ) × P) :=
  spin z.1.2 (X (z.1.1,z.2)) (D (z.1.1,z.2))

omit [CompactSpace P] in
lemma along_continuous {X D : Ω × P → ℝ} (hx : Continuous X) (hd : Continuous D) :
    Continuous (along X D) := by
  unfold along spin
  have pos (z : (Ω × ℝ) × P) : 1+z.1.2^2 ≠ 0 :=
    ne_of_gt (by linarith [sq_nonneg z.1.2])
  fun_prop (disch := exact pos _)

/-- Limiting switches from which arbitrarily small axial rotations can
fail must have a contact on the first wall with the required transverse
sign. Start the rotations only where the first wall already holds. -/
theorem contact {R : Ω} {X Y D E : Ω × P → ℝ} (hx : Continuous X)
    (hy : Continuous Y) (hd : Continuous D) (he : Continuous E)
    (width : ∀ p, X (R,p) ≤ 1)
    (fail : ∀ U ∈ 𝓝 R, ∀ δ : ℝ, 0 < δ → ∃ r ∈ U, ∃ t ∈ Icc (0 : ℝ) δ, ∃ p : P,
      X (r,p) ≤ 1 ∧ 1 < spin t (X (r,p)) (D (r,p)) ∧ 1 < spin t (Y (r,p)) (E (r,p))) :
    ∃ p : P, X (R,p) = 1 ∧ 1 ≤ Y (R,p) ∧ 0 ≤ D (R,p) := by
  let bad := {z : (Ω × ℝ) × P | 1 ≤ along X D z ∧ 1 ≤ along Y E z ∧ 0 ≤ D (z.1.1,z.2)}
  have hc : IsClosed bad := (isClosed_le continuous_const (along_continuous hx hd)).and
    ((isClosed_le continuous_const (along_continuous hy he)).and
      (isClosed_le continuous_const (hd.comp (show Continuous
        (fun z : (Ω × ℝ) × P => (z.1.1,z.2)) by fun_prop))))
  have hmem : (R,(0:ℝ)) ∈ Prod.fst '' bad := by
    by_contra h
    have ho := (isClosedMap_fst_of_compactSpace bad hc).isOpen_compl.mem_nhds h
    obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp ho
    obtain ⟨ε,hε,ball⟩ := Metric.mem_nhds_iff.mp hv
    obtain ⟨r,hr,t,ht,p,hp,h₁,h₂⟩ := fail U hu (min 1 (ε/2))
      (lt_min (by norm_num) (by linarith))
    have ht' : t ∈ V := by
      apply ball
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      linarith [(le_min_iff.mp ht.2).2]
    have pos : 0 ≤ D (r,p) := by
      by_contra! neg
      exact h₁.not_ge (spin_safe ⟨ht.1,(le_min_iff.mp ht.2).1⟩ hp neg.le)
    exact sub (show (r,t) ∈ U ×ˢ V from ⟨hr,ht'⟩) ⟨((r,t),p),⟨h₁.le,h₂.le,pos⟩,rfl⟩
  obtain ⟨⟨⟨r,t⟩,p⟩,hp,h⟩ := hmem
  change (r,t) = (R,0) at h
  cases h
  simp only [bad,mem_ofPred_eq,along,spin_zero] at hp
  exact ⟨p,le_antisymm (width p) hp.1,hp.2⟩

#print axioms spin_isometry
#print axioms spin_safe
#print axioms contact

end
end OrourkeSofa.SwitchContacts
