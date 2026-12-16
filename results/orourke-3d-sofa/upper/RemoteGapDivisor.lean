import RemoteDivisor
import RemoteOneSided

/-!
# Arbitrary integer refinement for the padded grid

The translation of a fine placement can stay fixed in the coarse
test. The added allowance accounts for doubling the material.
-/

namespace OrourkeSofa.Remote.GapDivisor

open Set Matrix Limit Distant Clearance RemoteGraph Padded AnyGrid GapCount
noncomputable section

variable {n k : ℕ} {M : ℝ} {S : Set (Index (k*n))} {L : ℚ}
variable (hk : 0 < k) (hn : 0 < n)

theorem cell_sub (j : Facet (k*n)) :
    cell (orientations (Nat.mul_pos hk hn)) j ⊆ cell (orientations hn) (Divisor.project hk j) :=
  image_mono (Divisor.cell hk hn j)

theorem close (j : Facet (k*n)) (i : Index (k*n)) (t : P) :
    Near (applyPose (Padded.center (orientations (Nat.mul_pos hk hn)) j,t) ((2:ℝ) • siteAt i))
      (applyPose (Padded.center (orientations hn) (Divisor.project hk j),t)
        ((2:ℝ) • siteAt (Divisor.coarse hk i))) (4*Divisor.gap k n) := by
  have a := facet_inside hn _ (facet_marked (Divisor.project hk j))
  have b := facet_inside (Nat.mul_pos hk hn) _ (facet_marked j)
  have d := Divisor.nonneg hk hn
  have z : (0:P) ∈ box := by simp [box]
  have nz : Near 0 0 (Divisor.gap k n/2) := fun r => by simp; positivity
  have v := cube_inside (Nat.mul_pos hk hn) i (cube_marked i)
  intro r
  have up := difference_error d a b (Divisor.center hk hn j) v z (Divisor.material_center hk hn i) nz r
  have lo := difference_error d a b (Divisor.center hk hn j) z v nz (Divisor.material_center hk hn i) r
  simp only [← matrix_action a,← matrix_action b,mulVec_zero,Pi.zero_apply,sub_zero] at up lo
  change |applyPose (matrixOf (facetCenter j),t) ((2:ℝ) • siteAt i) r-
    applyPose (matrixOf (facetCenter (Divisor.project hk j)),t)
      ((2:ℝ) • siteAt (Divisor.coarse hk i)) r| ≤ _
  simp only [applyPose,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [abs_le]
  constructor <;> linarith

theorem project (j : Facet (k*n)) {F G : P → Prop}
    (f : ∀ a b, Near a b (4*Divisor.gap k n) → F a → G b)
    (h : fits (material (Nat.mul_pos hk hn)) (orientations (Nat.mul_pos hk hn)) S j F) :
    fits (material hn) (orientations hn) (Divisor.coarse hk '' S) (Divisor.project hk j) G := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact f _ _ (close hk hn j i t) (h i hi)

theorem accepted
    (h : AnyGrid.accepted (material (Nat.mul_pos hk hn)) (orientations (Nat.mul_pos hk hn)) M S) :
    AnyGrid.accepted (material hn) (orientations hn) M (Divisor.coarse hk '' S) := by
  obtain ⟨c,a,b,one,first,last,walk⟩ := h
  have f {x y} (hx : Near x y (4*Divisor.gap k n)) := perturb hx M (Padded.error (k*n))
  have eq : Padded.error (k*n) + 4*Divisor.gap k n = Padded.error n := by
    unfold Padded.error Divisor.gap
    ring
  simp only [eq] at f
  let m := Nat.mul_pos hk hn
  let g : Nodes (material m) (orientations m) S M →
      Nodes (material hn) (orientations hn) (Divisor.coarse hk '' S) M :=
    fun v => ⟨Divisor.project hk v.val,project hk hn v.val (fun _ _ e => (f e).1) v.property⟩
  exact ⟨Divisor.linked hk hn c,g a,g b,cell_sub hk hn _ one,
    project hk hn a.val (fun _ _ e => (f e).2.1) first,
    project hk hn b.val (fun _ _ e => (f e).2.2) last,
    parent_walk _ _ g (fun v => cell_sub hk hn v.val) walk⟩

include hk hn in
theorem count (hm : 0 < (L:ℝ)) : number L (k*n) ≤ k^3*number L n := by
  obtain ⟨T,h,e⟩ := largest (Nat.mul_pos hk hn) hm
  let U := T.image (Divisor.coarse hk)
  have good : success L U := by
    rw [exact_test U hn hm,show (U : Set (Index n)) = Divisor.coarse hk '' (T:Set (Index (k*n))) from
      Finset.coe_image]
    exact accepted hk hn ((exact_test T (Nat.mul_pos hk hn) hm).mp h)
  have i : U.card ≤ number L n := Finset.le_sup (f:=Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)
  have sub : T.card ≤ k^3*U.card := by
    have c := Divisor.children hk (T:Set (Index (k*n)))
    rwa [← Finset.coe_image,ncard_coe_finset,ncard_coe_finset] at c
  rw [e]
  exact sub.trans (Nat.mul_le_mul_left _ i)

#print axioms cell_sub
#print axioms close
#print axioms project
#print axioms accepted
#print axioms count

end
end OrourkeSofa.Remote.GapDivisor
