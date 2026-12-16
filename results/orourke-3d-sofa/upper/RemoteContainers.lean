import RemotePoseClass

/-!
# Maximal components of the material admitted by a fixed pose family

A fixed compact connected trace forces every allowable material point
through a common square. Its swept intersection is compact. The same
bound works when all poses of a passing body are prescribed.
-/

namespace OrourkeSofa.Remote.Containers

open Set Matrix MeasureTheory PoseClass Limit CompactFamily
noncomputable section

variable {M : ℝ} {B C U : Set P} {g t : MatrixPose} {K : Set MatrixPose}

def swept (M : ℝ) (g t : MatrixPose) (K : Set MatrixPose) :=
  {p | inlet (applyPose g p) ∧ outlet M (applyPose t p) ∧ ∀ u ∈ K, corridor M (applyPose u p)}

theorem closed (M : ℝ) (g t : MatrixPose) (K : Set MatrixPose) : IsClosed (swept M g t K) := by
  have f (u : MatrixPose) : Continuous (applyPose u) :=
    (rot_continuous u.1).add continuous_const
  have h : IsClosed {p | ∀ u ∈ K, corridor M (applyPose u p)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun _ =>
      corridor_closed continuous_const (f u)
  exact (inlet_closed (f g)).inter ((outlet_closed continuous_const (f t)).inter h)

theorem middle (hm : 0 < M) (k : IsConnected K) (a : g ∈ K) (b : t ∈ K)
    {p : P} (hp : p ∈ swept M g t K) :
    ∃ u ∈ K, applyPose u p ∈ cube (M+2) := by
  have f : Continuous (fun u => applyPose u p 1) :=
    (continuous_apply 1).comp
      (Opposition.action_cont.comp (continuous_id.prodMk (continuous_const (y:=p))))
  have hi := hp.1.2.2.1
  have lo := hp.2.1.2.2.1
  obtain ⟨u,i,e⟩ := k.2.intermediate_value a b f.continuousOn
    (show 1+M/2 ∈ Icc (applyPose g p 1) (applyPose t p 1) from ⟨by linarith,by linarith⟩)
  obtain ⟨x,y,z,w,j,l⟩ := (corridor_iff_pos hm _).mp (hp.2.2 _ i)
  have r := j.resolve_right (by linarith)
  have s := l.resolve_left (by linarith)
  refine ⟨u,i,?_,?_⟩
  · intro d
    change -(M+2) ≤ applyPose u p d
    fin_cases d <;> linarith!
  · intro d
    change applyPose u p d ≤ M+2
    fin_cases d <;> linarith!

theorem compact_swept (hm : 0 < M) (c : IsCompact K) (k : IsConnected K)
    (a : g ∈ K) (b : t ∈ K) (h : ∀ u ∈ K, u.1 ∈ SO) : IsCompact (swept M g t K) := by
  let F := fun z : MatrixPose × P => z.1.1ᵀ *ᵥ (z.2 - z.1.2)
  have f : Continuous F := (continuous_fst.fst.matrix_transpose).matrix_mulVec
    (continuous_snd.sub continuous_fst.snd)
  have d : IsCompact (cube (M+2)) := isCompact_Icc
  refine ((c.prod d).image f).of_isClosed_subset (closed _ _ _ _) ?_
  intro p hp
  obtain ⟨u,i,j⟩ := middle hm k a b hp
  exact ⟨(u,applyPose u p),⟨i,j⟩,by simp [F,applyPose,mulVec_mulVec,left_rot (h u i)]⟩

/-- A closed set specified by all legal, inlet and outlet poses of B. -/
def envelope (B : Set P) := {p | keeps B {p}}

theorem keeps_iff : keeps B C ↔ C ⊆ envelope B := by
  constructor
  · exact fun h _ i => compose h (PoseClass.restrict (singleton_subset_iff.mpr i))
  intro sub m hm
  have f (p : P) (hp : p ∈ C) : keeps B {p} := sub hp
  exact ⟨fun _ h => ⟨h.1,fun p hp => ((f p hp m hm).1 h).2 p rfl⟩,
    fun g e a p hp => (f p hp m hm).2.1 g e a p rfl,
    fun g e a p hp => (f p hp m hm).2.2 g e a p rfl⟩

theorem compact_envelope (hm : 0 < M) (pass : physicalContinuum M B) :
    IsCompact (envelope B) := by
  have full : keeps B (envelope B) := keeps_iff.mpr (Subset.refl _)
  have cl := closure_subset_iff_isClosed.mp (keeps_iff.mp (closed_extension full))
  obtain ⟨g,t,en,ex,K,c,k,i,a,b⟩ := pass
  obtain ⟨l,f,w⟩ := full M hm
  exact (compact_swept hm c k a b (fun _ j => (i j).1)).of_isClosed_subset cl
    (fun p hp => ⟨f g (i a).1 en _ hp,w t (i b).1 ex _ hp,fun _ j => (l (i j)).2 p hp⟩)

def component (U C : Set P) := ∃ p ∈ U, C = connectedComponentIn U p

theorem part (h : component U C) (c : IsCompact U) : Grow.piece U C := by
  obtain ⟨p,hp,rfl⟩ := h
  have k := isConnected_connectedComponentIn_iff.mpr hp
  have j := connectedComponentIn_subset U p
  exact ⟨c.of_isClosed_subset (closure_subset_iff_isClosed.mp
    (k.2.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hp))
      (closure_minimal j c.isClosed))) j,k,j⟩

theorem apart (h : component U B) (k : component U C) (ne : B ≠ C) : Disjoint B C := by
  obtain ⟨p,_,rfl⟩ := h
  obtain ⟨q,_,rfl⟩ := k
  exact disjoint_left.mpr fun _ i j =>
    ne ((connectedComponentIn_eq i).trans (connectedComponentIn_eq j).symm)

theorem extend (k : IsConnected B) (i : B ⊆ U) : ∃ C, component U C ∧ B ⊆ C := by
  obtain ⟨p,hp⟩ := k.nonempty
  exact ⟨_,⟨p,i hp,rfl⟩,k.2.subset_connectedComponentIn hp i⟩

theorem finite_large (c : IsCompact U) {d : ℝ} (p : 0 < d) :
    Set.Finite {C | component U C ∧ d ≤ vol C} := by
  by_contra inf
  obtain ⟨n,a⟩ := exists_nat_gt (vol U/d)
  obtain ⟨F,s,e⟩ := Set.Infinite.exists_subset_card_eq inf n
  have f (T : Set P) (h : T ∈ F) := part (s h).1 c
  have sub : (⋃ T ∈ F, T) ⊆ U := iUnion₂_subset fun T h => (f T h).2.2
  have pair : Set.PairwiseDisjoint (F : Set (Set P)) id :=
    fun _ i _ j ne => apart (s i).1 (s j).1 ne
  have b : (n:ℝ)*d ≤ vol U := calc
    _ = ∑ _T ∈ F, d := by rw [Finset.sum_const,e,nsmul_eq_mul]
    _ ≤ ∑ T ∈ F, vol T := Finset.sum_le_sum fun _ h => (s h).2
    _ = vol (⋃ T ∈ F, T) := (measureReal_biUnion_finset pair
      (fun T h => (f T h).1.measurableSet) (fun T h => (f T h).1.measure_ne_top)).symm
    _ ≤ vol U := Grow.mono sub c
  exact ((div_lt_iff₀ p).mp a).not_ge b

/-- A maximum exists even for a subfamily that is not closed
in the topology on compact sets. -/
theorem largest (c : IsCompact U) (A : Set P → Prop) (some : ∃ T, component U T ∧ A T) :
    ∃ T, component U T ∧ A T ∧ ∀ L, component U L → A L → vol L ≤ vol T := by
  classical
  by_cases pos : ∃ T, component U T ∧ A T ∧ 0 < vol T
  · obtain ⟨T,t,k,d⟩ := pos
    let D := {C | component U C ∧ A C ∧ vol T ≤ vol C}
    have f : D.Finite := (finite_large c d).subset (fun _ i => ⟨i.1,i.2.2⟩)
    obtain ⟨W,h,m⟩ := Finset.exists_max_image f.toFinset vol
      ⟨T,f.mem_toFinset.mpr ⟨t,k,le_rfl⟩⟩
    obtain ⟨i,j,l⟩ := f.mem_toFinset.mp h
    refine ⟨W,i,j,fun L g b => ?_⟩
    rcases le_total (vol L) (vol T) with u|u
    · exact u.trans l
    exact m L (f.mem_toFinset.mpr ⟨g,b,u⟩)
  obtain ⟨T,t,k⟩ := some
  exact ⟨T,t,k,fun L i j => le_trans (le_of_not_gt fun l => pos ⟨L,i,j,l⟩)
    ENNReal.toReal_nonneg⟩

#print axioms closed
#print axioms middle
#print axioms compact_swept
#print axioms keeps_iff
#print axioms compact_envelope
#print axioms part
#print axioms apart
#print axioms extend
#print axioms finite_large
#print axioms largest

end
end OrourkeSofa.Remote.Containers
