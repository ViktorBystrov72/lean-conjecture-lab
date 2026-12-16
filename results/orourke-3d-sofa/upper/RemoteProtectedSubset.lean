import RemoteShave

/-!
# Connected subsets with a prescribed volume and a protected set

Let B be a compact connected body with null boundary. Every closed
subset Z of B can be enlarged inside B to a compact connected set of
any volume between |Z| and |B|. Even |Z| itself is allowed.
-/

namespace OrourkeSofa.Remote.ProtectedSubset

open Set Metric MeasureTheory Filter Topology Shave
noncomputable section

variable {K B Z : Set P} {v : ℝ}

def good (B Z K : Set P) := Grow.piece B K ∧ Z ⊆ K ∧ volume (frontier K) = 0

theorem regular (k : IsCompact K) (z : volume (frontier K) = 0) (x : P) (r : ℝ) :
    volume (frontier (cut K x r)) = 0 := by
  apply measure_mono_null _ (measure_union_null z (shell x r))
  rw [(compact k x r).isClosed.frontier_eq,k.isClosed.frontier_eq]
  rintro p ⟨i,j⟩
  by_cases s : p ∈ sphere x r
  · exact Or.inr s
  have a := outside p i s
  refine Or.inl ⟨i.1.resolve_right a,fun h => j ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp h,isClosed_closedBall.isOpen_compl.mem_nhds a]
    with q b c
  exact ⟨Or.inl b,fun f => c (ball_subset_closedBall f)⟩

theorem stable_good (B Z : Set P) : stable (interior B \ Z) (good B Z) := by
  refine ⟨fun _ a => a.1.1,?_⟩
  rintro K x r ⟨⟨c,k,i⟩,s,u⟩ hr sub hit
  refine ⟨⟨compact c x r,connected k hr hit,sdiff_subset.trans
    (union_subset i (sub.trans (sdiff_subset.trans interior_subset)))⟩,?_,regular c u x r⟩
  exact fun p hp => ⟨Or.inl (s hp),fun h => (sub (ball_subset_closedBall h)).2 hp⟩

theorem strict (hc : IsCompact B) (hb : IsConnected B) (z : volume (frontier B) = 0)
    (cl : IsClosed Z) (sub : Z ⊆ B) (lo : vol Z < v) (hi : v ≤ vol B) :
    ∃ T, good B Z T ∧ vol T = v := by
  apply target (stable_good B Z) ⟨⟨hc,hb,Subset.refl _⟩,sub,z⟩ (isOpen_interior.sdiff cl) _ hi
  have s : B \ (interior B \ Z) ⊆ frontier B ∪ Z := by
    rw [hc.isClosed.frontier_eq]
    rintro p ⟨a,b⟩
    by_cases k : p ∈ Z
    · exact Or.inr k
    exact Or.inl ⟨a,fun i => b ⟨i,k⟩⟩
  refine (measure_mono s).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [z,zero_add,← ENNReal.toReal_lt_toReal (hc.of_isClosed_subset cl sub).measure_ne_top
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans lo.le)]
  exact lo

/-- The closed endpoint follows by intersecting a decreasing sequence
of compact connected sets. Their excess volumes halve at each step. -/
theorem interval (hc : IsCompact B) (hb : IsConnected B) (z : volume (frontier B) = 0)
    (cl : IsClosed Z) (sub : Z ⊆ B) (lo : vol Z ≤ v) (hi : v ≤ vol B) :
    ∃ T, Grow.piece B T ∧ Z ⊆ T ∧ vol T = v := by
  let S := {K : Set P // good B Z K ∧ v ≤ vol K}
  have pick (K : S) : ∃ L : S, L.val ⊆ K.val ∧ vol L.val - v = (vol K.val - v)/2 := by
    obtain ⟨⟨⟨c,k,i⟩,s,u⟩,l⟩ := K.property
    rcases l.eq_or_lt with a|a
    · exact ⟨K,Subset.refl _,by linarith only [a]⟩
    obtain ⟨L,⟨⟨d,j,p⟩,t,w⟩,e⟩ := strict c k u cl s
      (show vol Z < (v+vol K.val)/2 by linarith) (by linarith)
    exact ⟨⟨L,⟨⟨d,j,p.trans i⟩,t,w⟩,by linarith⟩,p,by change vol L - _ = _; linarith⟩
  choose down hd he using pick
  let F := fun n : ℕ => down^[n] (⟨B,⟨⟨hc,hb,Subset.refl _⟩,sub,z⟩,hi⟩ : S)
  have step (n : ℕ) : F (n+1) = down (F n) := Function.iterate_succ_apply' _ _ _
  let C := fun n => (F n).val
  have shrink (n) : C (n+1) ⊆ C n := by unfold C; rw [step]; exact hd _
  have c (n) : IsCompact (C n) := (F n).property.1.1.1
  have k (n) : IsConnected (C n) := (F n).property.1.1.2.1
  let T := ⋂ n, C n
  have a : IsCompact T := (c 0).of_isClosed_subset
    (isClosed_iInter fun n => (c n).isClosed) (iInter_subset _ 0)
  have b := Limit.nested_connected C shrink c k
  refine ⟨T,⟨a,b,(iInter_subset C 0).trans (F 0).property.1.1.2.2⟩,
    subset_iInter fun n => (F n).property.1.2.1,?_⟩
  have ratio (n : ℕ) : vol (C n) - v = (1/2:ℝ)^n * (vol B - v) := by
    induction n with
    | zero => rw [pow_zero,one_mul]; rfl
    | succ n ih =>
      have e : vol (C (n+1)) - v = (vol (C n) - v)/2 := by unfold C; rw [step]; exact he _
      rw [e,ih,pow_succ]
      ring
  have lim : Tendsto (fun n => vol (C n)) atTop (𝓝 (vol T)) :=
    (ENNReal.tendsto_toReal a.measure_ne_top).comp
      (tendsto_measure_iInter_atTop (μ:=volume) (s:=C)
        (fun n => (c n).measurableSet.nullMeasurableSet) (antitone_nat_of_succ_le shrink)
        ⟨0,(c 0).measure_ne_top⟩)
  have q : Tendsto (fun n => vol (C n) - v) atTop (𝓝 0) := by
    simp_rw [ratio]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (vol B - v)
  exact sub_eq_zero.mp (tendsto_nhds_unique (lim.sub_const v) q)

#print axioms regular
#print axioms stable_good
#print axioms strict
#print axioms interval

end
end OrourkeSofa.Remote.ProtectedSubset
