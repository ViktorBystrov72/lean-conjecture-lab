module

public import ConjectureLab.Orourke.RemoteSeries

/-!
# Coherent outer approximations to a single extremal shape

An inverse sequence of finite nonempty sets need not have surjective
bonding maps. Compatible choices nevertheless exist. At every level
we retain only accepted selections whose *unscaled* volume is at
least the value of the series. Taking parents preserves this condition.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Limit

open Set Filter Topology MeasureTheory RemoteGrid

noncomputable section

/-- A finite prefix can be obtained by projecting its last member. -/
lemma project_back {α : ℕ → Type*} [∀ i, Nonempty (α i)]
    (down : ∀ i, α (i+1) → α i) (n : ℕ) (x : α n) :
    ∃ f : (i : ℕ) → α i, f n = x ∧ ∀ i < n, down i (f (i+1)) = f i := by
  induction n with
  | zero =>
    let f : (i : ℕ) → α i := fun _ => Classical.arbitrary _
    exact ⟨Function.update f 0 x,Function.update_self _ _ _,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨f,hf,hs⟩ := ih (down n x)
    refine ⟨Function.update f (n+1) x,Function.update_self _ _ _,?_⟩
    intro i hi
    rw [Function.update_of_ne (by omega : i ≠ n+1)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
    · rw [Function.update_of_ne (by omega : i+1 ≠ n+1)]
      exact hs i h
    · subst i
      rw [Function.update_self,hf]

theorem coherent {α : ℕ → Type*} [∀ i, Nonempty (α i)] [∀ i, Finite (α i)]
    (down : ∀ i, α (i+1) → α i) :
    ∃ f : (i : ℕ) → α i, ∀ i, down i (f (i+1)) = f i := by
  let _ : ∀ i, TopologicalSpace (α i) := fun _ => ⊥
  let _ : ∀ i, DiscreteTopology (α i) := fun _ => ⟨rfl⟩
  let _ : ∀ i, CompactSpace (α i) := fun _ => Finite.compactSpace
  let C (i : ℕ) := {f : (j : ℕ) → α j | down i (f (i+1)) = f i}
  have closed (i : ℕ) : IsClosed (C i) :=
    isClosed_eq ((show Continuous (down i) from continuous_of_discreteTopology).comp
      (continuous_apply (i+1))) (continuous_apply i)
  let F (n : ℕ) := ⋂ i < n, C i
  have cls (n : ℕ) : IsClosed (F n) := isClosed_iInter (fun i => isClosed_iInter
    (fun _ => closed i))
  have step (n : ℕ) : F (n+1) ⊆ F n :=
    fun _ h => mem_iInter₂.mpr (fun i hi => mem_iInter₂.mp h i (by omega))
  have fine (n : ℕ) : (F n).Nonempty := by
    obtain ⟨f,_,hf⟩ := project_back down n (Classical.arbitrary _)
    exact ⟨f,mem_iInter₂.mpr hf⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F step fine (cls 0).isCompact cls
  exact ⟨f,fun i => mem_iInter₂.mp (mem_iInter.mp hf (i+1)) i (Nat.lt_succ_self i)⟩

/-- The intersection of nested compact connected sets is connected. -/
theorem nested_connected {X : Type*} [TopologicalSpace X] [T4Space X]
    (C : ℕ → Set X) (sub : ∀ i, C (i+1) ⊆ C i)
    (hc : ∀ i, IsCompact (C i)) (hk : ∀ i, IsConnected (C i)) :
    IsConnected (⋂ i, C i) := by
  have closed : IsClosed (⋂ i, C i) := isClosed_iInter (fun i => (hc i).isClosed)
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C sub
    (fun i => (hk i).nonempty) (hc 0) (fun i => (hc i).isClosed),?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed closed).mpr
  intro u v hu hv cov hd
  obtain ⟨U,V,hU,hV,huU,hvV,dis⟩ := normal_separation hu hv hd
  have anti : Antitone C := antitone_nat_of_succ_le sub
  obtain ⟨i,hi⟩ := exists_subset_nhds_of_isCompact anti.directed_ge hc
    ((hU.union hV).mem_nhdsSet.mpr (cov.trans (union_subset_union huU hvV)))
  have hh : C i ∩ (U ∩ V) = ∅ := by rw [dis.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp (hk i).2 _ _ hU hV hi hh with H|H
  · exact Or.inl (fun p hp => (cov hp).resolve_right (fun h =>
      disjoint_left.mp dis (H (mem_iInter.mp hp i)) (hvV h)))
  · exact Or.inr (fun p hp => (cov hp).resolve_left (fun h =>
      disjoint_left.mp dis (huU h) (H (mem_iInter.mp hp i))))

/-- One level of the inverse system. The real volume threshold is
used for existence; the finite tree in the paper uses integer tests. -/
abbrev Candidate {n : ℕ} (hn : 0 < n) :=
  {S : Set (Index n) // accepted hn S ∧ value ≤ vol ((material hn).raw S)}

variable {n m : ℕ} {hn : 0 < n} {hm : 0 < m}

def shell (s : Candidate hn) : Set P := (material hn).raw s.val

lemma available (hn : 0 < n) : Nonempty (Candidate hn) := by
  obtain ⟨S,hs,hc⟩ := realize (material hn) (orientations hn)
  exact ⟨⟨S,hs,by rw [cover_vol hn,hc]; exact (enclosure hn).2⟩⟩

lemma compact_shell (s : Candidate hn) : IsCompact (shell s) :=
  (material hn).raw_compact _

lemma connected_shell (s : Candidate hn) : IsConnected (shell s) :=
  ((material hn).raw_path s.property.1.1).isConnected

lemma inside_shell (s : Candidate hn) : shell s ⊆ box :=
  (material hn).raw_inside _

lemma bounds (s : Candidate hn) :
    value ≤ vol (shell s) ∧ vol (shell s) ≤ countAt hn / (n : ℝ)^3 := by
  refine ⟨s.property.2,?_⟩
  rw [shell,cover_vol]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (le_best (material hn) (orientations hn) s.property.1)) (by positivity)

/-- The finer union is contained in the coarser one, and every
selected coarse cube has a selected descendant. -/
def Refines (s : Candidate hn) (t : Candidate hm) : Prop :=
  shell t ⊆ shell s ∧ ∀ i ∈ s.val, ∃ j ∈ t.val, cubeAt m j ⊆ cubeAt n i

theorem parent_exists (hn : 0 < n) (t : Candidate (twice_pos hn)) :
    ∃ s : Candidate hn, Refines s t := by
  let S := parent (n:=n) '' t.val
  have sub : shell t ⊆ (material hn).raw S := by
    intro p hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨parent j.val,mem_image_of_mem _ j.property⟩,cube_parent j.val hj⟩
  have enough : value ≤ vol ((material hn).raw S) :=
    (bounds t).1.trans (ENNReal.toReal_mono ((material hn).raw_compact S).measure_ne_top
      (measure_mono sub))
  refine ⟨⟨S,accepted_parent hn t.property.1,enough⟩,sub,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j,hj,cube_parent j⟩

abbrev Stage (i : ℕ) := Candidate (level_pos i)

lemma descend (i : ℕ) : ∀ t : Stage (i+1), ∃ s : Stage i, Refines s t := by
  have step (m : ℕ) (hm : 0 < m) (h : m = 2*2^i) :
      ∀ t : Candidate hm, ∃ s : Stage i, Refines s t := by
    subst m
    exact parent_exists (level_pos i)
  exact step _ (level_pos (i+1)) (pow_succ' 2 i)

theorem branch : ∃ f : (i : ℕ) → Stage i, ∀ i, Refines (f i) (f (i+1)) := by
  let _ : ∀ i, Nonempty (Stage i) := fun i => available (level_pos i)
  choose down hdown using descend
  obtain ⟨f,hf⟩ := coherent (α:=Stage) down
  exact ⟨f,fun i => hf i ▸ hdown i (f (i+1))⟩

variable (f : (i : ℕ) → Stage i)

def core : Set P := ⋂ i, shell (f i)

lemma core_subset (i : ℕ) : core f ⊆ shell (f i) := iInter_subset _ i

lemma core_inside : core f ⊆ box := (core_subset f 0).trans (inside_shell _)

lemma core_compact : IsCompact (core f) :=
  (compact_shell (f 0)).of_isClosed_subset
    (isClosed_iInter (fun i => (compact_shell (f i)).isClosed)) (core_subset f 0)

variable (hf : ∀ i, Refines (f i) (f (i+1)))

include hf

lemma core_connected : IsConnected (core f) :=
  nested_connected _ (fun i => (hf i).1) (fun i => compact_shell (f i))
    (fun i => connected_shell (f i))

lemma core_volume : vol (core f) = value := by
  let C (i : ℕ) := shell (f i)
  have h : Antitone C := antitone_nat_of_succ_le (fun i => (hf i).1)
  have limit : Tendsto (fun i => vol (C i)) atTop (𝓝 (vol (core f))) :=
    (ENNReal.tendsto_toReal (core_compact f).measure_ne_top).comp
      (tendsto_measure_iInter_atTop (μ:=volume) (s:=C)
        (fun i => (compact_shell (f i)).measurableSet.nullMeasurableSet) h
        ⟨0,(compact_shell (f 0)).measure_ne_top⟩)
  refine tendsto_nhds_unique limit (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds upper_limit (fun i => (bounds (f i)).1) ?_)
  intro i
  simpa only [C,outer,A,Nat.cast_pow,Nat.cast_ofNat] using (bounds (f i)).2

/-- Every chosen cube meets the limiting shape, including cubes that
survive only along a lower-dimensional part of the shape. -/
theorem meets_core (i : ℕ) (x : Index (2^i)) (hx : x ∈ (f i).val) :
    (core f ∩ cubeAt (2^i) x).Nonempty := by
  let Q := cubeAt (2^i) x
  let F (j : ℕ) := shell (f j) ∩ Q
  have sub (j : ℕ) : F (j+1) ⊆ F j :=
    inter_subset_inter (hf j).1 Subset.rfl
  have hdesc (j : ℕ) (h : i ≤ j) :
      ∃ y ∈ (f j).val, cubeAt (2^j) y ⊆ Q := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨x,hx,Subset.rfl⟩
    | succ j _ ih =>
      obtain ⟨y,hy,suby⟩ := ih
      obtain ⟨z,hz,subz⟩ := (hf j).2 y hy
      exact ⟨z,hz,subz.trans suby⟩
  have all (j : ℕ) : (F j).Nonempty := by
    obtain ⟨y,hy,suby⟩ := hdesc (max i j) (le_max_left _ _)
    have anti : Antitone F := antitone_nat_of_succ_le sub
    exact Set.Nonempty.mono (anti (le_max_right i j))
      ⟨siteAt y,mem_iUnion.mpr ⟨⟨y,hy⟩,cube_marked y⟩,suby (cube_marked y)⟩
  have hc (j : ℕ) : IsCompact (F j) := (compact_shell _).inter_right isClosed_Icc
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F sub all (hc 0) (fun j => (hc j).isClosed)
  exact ⟨p,mem_iInter.mpr (fun j => (mem_iInter.mp hp j).1),(mem_iInter.mp hp 0).2⟩

theorem shell_distance (i : ℕ) : shell (f i) ⊆ Metric.cthickening (step (2^i)) (core f) := by
  refine Subset.trans ?_ (filled_near (level_pos i) (core f))
  intro p hp
  obtain ⟨x,hx⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨⟨x.val,meets_core f hf i x.val x.property⟩,hx⟩

end
end OrourkeSofa.Remote.Limit
