import RemoteVisibility
import RemoteShellVolume

/-!
# Exterior access with one bend

The first leg follows one fixed direction. At the bend one can
escape along one of the 26 lattice rays. The points from which there
is no escape form a compact connected enlargement with the original
pose tests. For a saturated body even its boundary suffices as input.
-/

namespace OrourkeSofa.Remote.OneBend

open Set Matrix MeasureTheory Octants Visibility PoseClass Saturation ShellVolume
noncomputable section

variable {Z B : Set P} {d p : P} {r : ℝ}

def block (d : P) (Z : Set P) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x+t • d ∈ Z ∧ ∀ s ∈ Icc 0 t, x+s • d ∈ shadow Z}

def leg (d : P) (Z : Set P) (t : ℝ) :=
  {x | ∃ s ∈ Icc 0 t, x+s • d ∈ Z}

theorem base (d : P) (Z : Set P) : Z ⊆ block d Z := by
  intro x hx
  refine ⟨0,le_rfl,by simpa using hx,fun s h => ?_⟩
  simpa [le_antisymm h.2 h.1] using (contains Z hx)

theorem inside (d : P) (Z : Set P) : block d Z ⊆ shadow Z := by
  rintro x ⟨t,a,_,h⟩
  simpa using h 0 ⟨le_rfl,a⟩

theorem mono (d : P) (i : Z ⊆ B) : block d Z ⊆ block d B := by
  rintro x ⟨t,a,b,h⟩
  exact ⟨t,a,i b,fun s e => visible i (h s e)⟩

theorem shadow_twice (Z : Set P) : shadow (shadow Z) = shadow Z := by
  refine Subset.antisymm (fun x h k i => ?_) (contains _)
  obtain ⟨s,l,b⟩ := h k i
  obtain ⟨t,a,c⟩ := b k i
  exact ⟨s+t,add_nonneg l a,by rwa [add_smul,← add_assoc]⟩

theorem unchanged (d : P) (Z : Set P) : shadow (block d Z) = shadow Z :=
  Subset.antisymm ((visible (inside _ _)).trans_eq (shadow_twice _)) (visible (base _ _))

theorem idempotent (d : P) (Z : Set P) : block d (block d Z) = block d Z := by
  refine Subset.antisymm ?_ (base _ _)
  rintro x ⟨s,a,⟨t,b,h,k⟩,f⟩
  refine ⟨s+t,add_nonneg a b,by rwa [add_smul,← add_assoc],?_⟩
  rintro u ⟨l,i⟩
  rcases le_total u s with q|q
  · rw [← unchanged d Z]
    exact f u ⟨l,q⟩
  have e := k (u-s) ⟨sub_nonneg.mpr q,by linarith⟩
  rwa [add_assoc,← add_smul,show s+(u-s)=u by ring] at e

theorem escape_test (c : IsCompact Z) (hd : direction d) :
    p ∈ block d Z ↔ ∀ t : ℝ, 0 ≤ t → p ∈ leg d Z t ∨ p+t • d ∈ shadow Z := by
  constructor
  · rintro ⟨r,a,b,h⟩ t i
    rcases le_total r t with e|e
    · exact Or.inl ⟨r,⟨a,e⟩,b⟩
    exact Or.inr (h t ⟨i,e⟩)
  · intro h
    have j : p ∈ hit d Z := by
      rcases h 0 le_rfl with ⟨t,b,e⟩|i
      · exact ⟨t,b.1,e⟩
      simpa using i d hd
    obtain ⟨t,a,b⟩ := j
    let V := {u ∈ Icc 0 t | p+u • d ∈ Z}
    have k : IsCompact V := isCompact_Icc.inter_right
      (c.isClosed.preimage (show Continuous (fun u : ℝ => p+u • d) by fun_prop))
    obtain ⟨r,⟨⟨l,i⟩,e⟩,m⟩ := k.exists_isLeast ⟨t,⟨a,le_rfl⟩,b⟩
    refine ⟨r,l,e,?_⟩
    rintro s ⟨g,w⟩
    rcases h s g with ⟨u,⟨u₀,u₁⟩,f⟩|f
    · have r₀ : r ≤ u := m ⟨⟨u₀,u₁.trans (w.trans i)⟩,f⟩
      rw [le_antisymm w (r₀.trans u₁)]
      exact contains _ e
    exact f

theorem closed (c : IsCompact Z) (hd : direction d) : IsClosed (block d Z) := by
  have l (t : ℝ) : IsClosed (leg d Z t) :=
    CompactFamily.project_closed isCompact_Icc (c.isClosed.preimage
      (show Continuous (fun z : P × ℝ => z.1+z.2 • d) by fun_prop))
  rw [show block d Z = {p | ∀ t : ℝ, 0 ≤ t → p ∈ leg d Z t ∨ p+t • d ∈ shadow Z} from
    Set.ext fun _ => escape_test c hd]
  simp only [ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    (l t).union ((Visibility.closed c).preimage (continuous_id.add continuous_const))

theorem linked (k : IsConnected Z) (d : P) : IsConnected (block d Z) := by
  obtain ⟨x,hx⟩ := k.nonempty
  refine ⟨⟨x,base _ _ hx⟩,isPreconnected_of_forall x ?_⟩
  rintro y ⟨r,b,e,f⟩
  let g := fun t : ℝ => y+t • d
  have c : Continuous g := by unfold g; fun_prop
  have j : g '' Icc 0 r ⊆ block d Z := by
    rintro _ ⟨t,⟨l,u⟩,rfl⟩
    refine ⟨r-t,sub_nonneg.mpr u,?_,?_⟩
    · unfold g
      rw [add_assoc,← add_smul,show t+(r-t)=r by ring]
      exact e
    · intro s hs
      simp only [g,add_assoc,← add_smul]
      exact f _ ⟨add_nonneg l hs.1,by linarith [hs.2]⟩
  have u : (g '' Icc 0 r ∩ Z).Nonempty := ⟨_,⟨r,⟨b,le_rfl⟩,rfl⟩,e⟩
  exact ⟨_,union_subset j (base _ _),Or.inr hx,Or.inl ⟨0,⟨le_rfl,b⟩,by simp [g]⟩,
    (IsConnected.union u ((isConnected_Icc b).image _ c.continuousOn) k).2⟩

theorem valid (c : IsCompact Z) (k : IsConnected Z) (hd : direction d) :
    IsCompact (block d Z) ∧ IsConnected (block d Z) ∧ same Z (block d Z) :=
  ⟨(Visibility.compact c).of_isClosed_subset (closed c hd) (inside _ _),linked k _,
    compose (Visibility.equivalent Z).1 (PoseClass.restrict (inside _ _)),PoseClass.restrict (base _ _)⟩

theorem fixed (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hd : direction d) : block d B = B := by
  obtain ⟨a,b,_⟩ := valid c k hd
  exact Subset.antisymm (Reconstruct.maximal s c ⟨a,b,(inside _ _).trans (Visibility.allowed B)⟩
    (base _ _)) (base _ _)

theorem boundary (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hd : direction d) : block d (frontier B) = B := by
  have i : frontier B ⊆ B := frontier_subset_closure.trans_eq c.isClosed.closure_eq
  refine Subset.antisymm ((mono d i).trans_eq (fixed s c k hd)) ?_
  intro x hx
  by_cases u : x ∈ interior B
  · obtain ⟨r,l,z,h⟩ := Reconstruct.first c hd.1 u
    refine ⟨r,l,z,fun t b => ?_⟩
    rw [Visibility.boundary c]
    rcases eq_or_lt_of_le b.2 with e|e
    · exact contains _ (by rw [e]; exact i z)
    exact contains _ (interior_subset (h t ⟨b.1,e⟩))
  exact base _ _ (show x ∈ frontier B from ⟨subset_closure hx,u⟩)

theorem escape (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hd : direction d) (hp : p ∉ B) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ u ∈ Icc 0 t, p+u • d ∉ B) ∧
      ∃ v, direction v ∧ ∀ a : ℝ, 0 ≤ a → p+t • d+a • v ∉ B := by
  have h : p ∉ block d B := by rwa [fixed s c k hd]
  rw [escape_test c hd] at h
  push Not at h
  obtain ⟨t,i,j,l⟩ := h
  refine ⟨t,i,fun _ a b => j ⟨_,a,b⟩,?_⟩
  change ¬∀ v, direction v → p+t • d ∈ hit v B at l
  push Not at l
  obtain ⟨v,u,f⟩ := l
  exact ⟨v,u,fun _ a b => f ⟨_,a,b⟩⟩


theorem generate (c : IsCompact B) (k : IsConnected B) (hd : direction d) :
    ∃ Z, surface Z ∧ same B Z ∧ B ⊆ block d Z ∧ Z = frontier (block d Z) ∧
      vol B ≤ vol (block d Z) := by
  obtain ⟨C,a,b,i,h,s⟩ := PoseClass.complete c k
  obtain ⟨u,t,z,r⟩ := Shell.representative s a b
  refine ⟨frontier C,⟨u,t,z⟩,same_trans h r,?_⟩
  rw [boundary s a b hd]
  exact ⟨i,rfl,Grow.mono i a⟩

theorem ordinary {M v : ℝ} (hm : 0 < M) (hv : 0 ≤ v) (hd : direction d) :
    v ∈ physicalVolumes M ↔ ∃ Z, surface Z ∧ travels M Z ∧ v ≤ vol (block d Z) := by
  constructor
  · rintro ⟨T,c,k,p,rfl⟩
    obtain ⟨U,u,h,_,_,b⟩ := generate c k hd
    exact ⟨U,u,ClassMax.passage hm h.1 p,b⟩
  · rintro ⟨U,⟨a,b,_⟩,p,l⟩
    obtain ⟨i,j,h⟩ := valid a b hd
    exact VolumeSets.smaller hm ⟨_,i,j,ClassMax.passage hm h.1 p,rfl⟩ hv l

theorem relaxed {M v : ℝ} (hm : 0 < M) (hv : 0 ≤ v) (hd : direction d) :
    v ∈ Limit.relaxedVolumes M ↔ ∃ Z, surface Z ∧ Limit.physicalContinuum M Z ∧
      v ≤ vol (block d Z) := by
  constructor
  · rintro ⟨T,c,k,p,rfl⟩
    obtain ⟨U,u,h,_,_,b⟩ := generate c k hd
    exact ⟨U,u,ClassMax.trace hm h.1 p,b⟩
  · rintro ⟨U,⟨a,b,_⟩,p,l⟩
    obtain ⟨i,j,h⟩ := valid a b hd
    exact VolumeSets.relaxed_smaller hm ⟨_,i,j,ClassMax.trace hm h.1 p,rfl⟩ hv l

theorem six (hd : direction d) :
    Distant.V ∈ physicalVolumes 6 ↔ ∃ Z, surface Z ∧ travels 6 Z ∧
      Z = frontier (block d Z) ∧ vol (block d Z) = Distant.V := by
  constructor
  · rintro ⟨T,c,k,p,e⟩
    have m : (0:ℝ) < 6 := by norm_num
    have w : Margins.valueAt 6 = Distant.V := (Discrete.integer_series le_rfl).2.1
    have s := Saturation.ordinary m p (e.trans w.symm)
    obtain ⟨u,t,z,h⟩ := Shell.representative s c k
    refine ⟨_,⟨u,t,z⟩,ClassMax.passage m h.1 p,?_⟩
    rw [boundary s c k hd]
    exact ⟨rfl,e⟩
  · rintro ⟨U,⟨a,b,_⟩,p,_,e⟩
    obtain ⟨i,j,h⟩ := valid a b hd
    exact ⟨_,i,j,ClassMax.passage (by norm_num) h.1 p,e⟩

#print axioms base
#print axioms inside
#print axioms mono
#print axioms shadow_twice
#print axioms unchanged
#print axioms idempotent
#print axioms escape_test
#print axioms closed
#print axioms linked
#print axioms valid
#print axioms fixed
#print axioms boundary
#print axioms escape
#print axioms generate
#print axioms ordinary
#print axioms relaxed
#print axioms six

end
end OrourkeSofa.Remote.OneBend
