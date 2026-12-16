import RemoteOneSided

/-!
# Decreasing dyadic upper bounds for the relaxed maximum

Doubling the grid parameter divides the site and chart errors by two.
Projecting a fine walk to its parents uses precisely the other half
of the old tolerance. This holds even for vertices using both wings.
-/

namespace OrourkeSofa.Remote.GapRefinement

open Set Matrix Limit Distant Clearance Relation RemoteGraph Padded AnyGrid GapCount
open Filter Topology

def deficit (M : ℚ) (k : ℕ) := 8*number M (2^k)-number M (2^(k+1))

noncomputable section

variable {n : ℕ} {M : ℝ} {S : Set (Index (2*n))}

theorem doubling (n : ℕ) : Padded.error (2*n)+Padded.error (2*n) = Padded.error n := by
  unfold Padded.error step
  push_cast
  ring

theorem cell_sub (hn : 0 < n) (j : Facet (2*n)) :
    cell (orientations (twice_pos hn)) j ⊆ cell (orientations hn) (faceParent j) :=
  image_mono (facet_parent j)

theorem close (hn : 0 < n) (j : Facet (2*n)) (i : Index (2*n)) (t : P) :
    Near (applyPose (Padded.center (orientations (twice_pos hn)) j,t) ((2:ℝ) • siteAt i))
      (applyPose (Padded.center (orientations hn) (faceParent j),t) ((2:ℝ) • siteAt (parent i)))
      (Padded.error (2*n)) := by
  have a := facet_inside hn _ (facet_marked (faceParent j))
  have b := facet_inside (twice_pos hn) _ (facet_marked j)
  have d := step_nonneg (2*n)
  have z : (0:P) ∈ box := by simp [box]
  have nz : Near 0 0 (step (2*n)/2) := fun k => by simp; positivity
  have v := cube_inside (twice_pos hn) i (cube_marked i)
  intro k
  have up := difference_error d a b (center_parent j) v z (site_parent i) nz k
  have lo := difference_error d a b (center_parent j) z v nz (site_parent i) k
  simp only [← matrix_action a,← matrix_action b,mulVec_zero,Pi.zero_apply,sub_zero] at up lo
  change |applyPose (matrixOf (facetCenter j),t) ((2:ℝ) • siteAt i) k-
    applyPose (matrixOf (facetCenter (faceParent j)),t) ((2:ℝ) • siteAt (parent i)) k| ≤ _
  simp only [applyPose,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Padded.error]
  rw [abs_le]
  constructor <;> linarith

theorem project (hn : 0 < n) (j : Facet (2*n)) {F G : P → Prop}
    (f : ∀ a b, Near a b (Padded.error (2*n)) → F a → G b)
    (h : fits (material (twice_pos hn)) (orientations (twice_pos hn)) S j F) :
    fits (material hn) (orientations hn) (parent '' S) (faceParent j) G := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact f _ _ (close hn j i t) (h i hi)

theorem accepts_parent (hn : 0 < n)
    (h : AnyGrid.accepted (material (twice_pos hn)) (orientations (twice_pos hn)) M S) :
    AnyGrid.accepted (material hn) (orientations hn) M (parent '' S) := by
  obtain ⟨c,a,b,one,first,last,walk⟩ := h
  have f {x y} (hx : Near x y (Padded.error (2*n))) := perturb hx M (Padded.error (2*n))
  simp only [doubling] at f
  let g : Nodes (material (twice_pos hn)) (orientations (twice_pos hn)) S M →
      Nodes (material hn) (orientations hn) (parent '' S) M :=
    fun v => ⟨faceParent v.val,project hn v.val (fun _ _ e => (f e).1) v.property⟩
  exact ⟨linked_parent hn c,g a,g b,cell_sub hn _ one,
    project hn a.val (fun _ _ e => (f e).2.1) first,
    project hn b.val (fun _ _ e => (f e).2.2) last,
    parent_walk _ _ g (fun v => cell_sub hn v.val) walk⟩

variable {L : ℚ}

theorem count (hn : 0 < n) (hm : 0 < (L:ℝ)) : number L (2*n) ≤ 8*number L n := by
  obtain ⟨T,h,e⟩ := largest (twice_pos hn) hm
  let U := T.image (parent (n:=n))
  have good : success L U := by
    rw [exact_test U hn hm,show (U : Set (Index n)) = parent '' (T:Set (Index (2*n))) from
      Finset.coe_image]
    exact accepts_parent hn ((exact_test T (twice_pos hn) hm).mp h)
  have i : U.card ≤ number L n := Finset.le_sup (f:=Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩)
  have sub : T.card ≤ 8*U.card := by
    have c := parent_count (T:Set (Index (2*n)))
    rwa [← Finset.coe_image,ncard_coe_finset,ncard_coe_finset] at c
  rw [e]
  exact sub.trans (Nat.mul_le_mul_left 8 i)

theorem step_eq (hm : 0 < (L:ℝ)) (k : ℕ) :
    (estimate L (2^k):ℝ)-estimate L (2^(k+1)) = 8*(deficit L k:ℝ)/8^(k+1) := by
  have e : number L (2^(k+1)) ≤ 8*number L (2^k) := by
    rw [pow_succ']
    exact count (by positivity) hm
  unfold estimate deficit
  rw [Nat.cast_sub e]
  push_cast
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_mul,← pow_mul]
  ring

theorem series (hm : 0 < (L:ℝ)) :
    HasSum (fun k => 8*(deficit L k:ℝ)/8^(k+1)) ((estimate L 1:ℝ)-LeftLimit.relaxedAt L) := by
  have t : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have lim := (OneSided.to_maximum hm).comp t
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).mpr ?_
  have s (n : ℕ) : ∑ k ∈ Finset.range n, (8*(deficit L k:ℝ)/8^(k+1)) =
      (estimate L 1:ℝ)-estimate L (2^n) := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih,← step_eq hm]; ring
  simp_rw [s]
  exact tendsto_const_nhds.sub lim

#print axioms doubling
#print axioms cell_sub
#print axioms close
#print axioms project
#print axioms accepts_parent
#print axioms count
#print axioms step_eq
#print axioms series

end
end OrourkeSofa.Remote.GapRefinement
