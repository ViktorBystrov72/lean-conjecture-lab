import RemoteContainers

/-!
# The volume interval for an exact pose class

The whole family of admissible poses can be fixed in advance, including
poses at all other positive gaps. The largest volume is attained if the
prescription comes from a body with any relaxed passage.
-/

namespace OrourkeSofa.Remote.ClassMax

open Set MeasureTheory PoseClass Containers Limit
noncomputable section

variable {M : ℝ} {B C : Set P} {g t : MatrixPose} {K : Set MatrixPose}

def volumes (B : Set P) :=
  {v | ∃ T, IsCompact T ∧ IsConnected T ∧ same B T ∧ vol T = v}

theorem witness (hb : IsConnected B) (hm : 0 < M) (pass : physicalContinuum M B) :
    ∃ C, IsCompact C ∧ IsConnected C ∧ same B C ∧
      ∀ T, IsConnected T → same B T → vol T ≤ vol C := by
  have h := compact_envelope hm pass
  obtain ⟨A,a,i⟩ := Containers.extend hb
    (keeps_iff.mp (PoseClass.restrict (Subset.refl B)))
  obtain ⟨C,c,j,e⟩ := largest h (fun T => keeps T B) ⟨A,a,PoseClass.restrict i⟩
  obtain ⟨k,b,q⟩ := part c h
  refine ⟨C,k,b,⟨keeps_iff.mpr q,j⟩,?_⟩
  rintro T f ⟨u,v⟩
  obtain ⟨L,l,s⟩ := Containers.extend f (keeps_iff.mp u)
  exact (Grow.mono s (part l h).1).trans (e L l (compose (PoseClass.restrict s) v))

theorem interval (hb : IsConnected B) (hm : 0 < M) (pass : physicalContinuum M B) :
    ∃ C, IsCompact C ∧ IsConnected C ∧ same B C ∧ volumes B = Icc 0 (vol C) := by
  obtain ⟨C,c,b,h,a⟩ := witness hb hm pass
  refine ⟨C,c,b,h,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨T,_,k,i,rfl⟩
    exact ⟨ENNReal.toReal_nonneg,a T k i⟩
  · rintro v ⟨lo,hi⟩
    obtain ⟨T,u,w,e,l⟩ := all_volumes c b lo hi
    exact ⟨T,u,w,⟨compose h.1 l.1,compose l.2 h.2⟩,e⟩

/-- For a fixed trace it is enough to optimize over equivalent
representatives of its largest connected material component. -/
theorem fixed_trace (hm : 0 < M) (c : IsCompact K) (k : IsConnected K)
    (a : g ∈ K) (b : t ∈ K) (h : ∀ u ∈ K, u.1 ∈ SO) (ne : (swept M g t K).Nonempty) :
    ∃ C, component (swept M g t K) C ∧
      {v | ∃ T, Grow.piece (swept M g t K) T ∧ vol T = v} = Icc 0 (vol C) := by
  have hc := compact_swept hm c k a b h
  obtain ⟨p,hp⟩ := ne
  obtain ⟨C,i,_,m⟩ := largest hc (fun _ => True) ⟨_,⟨p,hp,rfl⟩,trivial⟩
  obtain ⟨cc,kc,j⟩ := part i hc
  refine ⟨C,i,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨T,f,rfl⟩
    obtain ⟨L,l,s⟩ := Containers.extend f.2.1 f.2.2
    exact ⟨ENNReal.toReal_nonneg,(Grow.mono s (part l hc).1).trans (m L l trivial)⟩
  · rintro v ⟨lo,hi⟩
    obtain ⟨T,u,w,e,l⟩ := all_volumes cc kc lo hi
    obtain ⟨r,d,f⟩ := l.1 M hm
    refine ⟨T,⟨u,w,?_⟩,e⟩
    intro q hq
    refine ⟨d g (h g a) (fun _ s => (j s).1) q hq,
      f t (h t b) (fun _ s => (j s).2.1) q hq,fun y hy => ?_⟩
    exact (r (show y ∈ legal M C from ⟨h y hy,fun _ s => (j s).2.2 y hy⟩)).2 q hq


theorem passage (hm : 0 < M) (h : keeps B C) (pass : travels M B) : travels M C := by
  obtain ⟨u,w,en,ex,path⟩ := pass
  obtain ⟨a,i,j⟩ := h M hm
  exact ⟨u,w,i _ path.source_mem.1 en,j _ path.target_mem.1 ex,path.mono a⟩

theorem trace (hm : 0 < M) (h : keeps B C) (pass : physicalContinuum M B) :
    physicalContinuum M C := by
  obtain ⟨u,w,en,ex,path⟩ := pass
  obtain ⟨a,i,j⟩ := h M hm
  refine ⟨u,w,i _ path.left.1 en,j _ path.right.1 ex,?_⟩
  obtain ⟨L,c,k,sub,f,l⟩ := path
  exact ⟨L,c,k,sub.trans a,f,l⟩

/-- The null representative can keep *every* pose test. Existence of
a zero-volume passage alone, without the class condition, is vacuous. -/
theorem zero_test (hm : 0 < M) (v : ℝ) : v ∈ physicalVolumes M ↔
    ∃ Z, IsCompact Z ∧ IsConnected Z ∧ vol Z = 0 ∧ travels M Z ∧ v ∈ volumes Z := by
  constructor
  · rintro ⟨T,c,k,p,rfl⟩
    obtain ⟨Z,a,b,e,h⟩ := all_volumes c k le_rfl ENNReal.toReal_nonneg
    exact ⟨Z,a,b,e,passage hm h.1 p,T,c,k,⟨h.2,h.1⟩,rfl⟩
  · rintro ⟨Z,_,_,_,p,T,c,k,h,e⟩
    exact ⟨T,c,k,passage hm h.1 p,e⟩

/-- Any obstruction to upgrading a trace survives at every smaller
volume, even on a null body. -/
theorem obstruction (hm : 0 < M) (c : IsCompact B) (k : IsConnected B)
    (p : physicalContinuum M B) (bad : ¬travels M B) {v : ℝ} (l : 0 ≤ v) (u : v ≤ vol B) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ vol T = v ∧ same B T ∧
      physicalContinuum M T ∧ ¬travels M T := by
  obtain ⟨T,a,b,e,h⟩ := all_volumes c k l u
  exact ⟨T,a,b,e,h,trace hm h.1 p,fun t => bad (passage hm h.2 t)⟩

theorem upgrade (hm : 0 < M) :
    (∀ T, IsCompact T → IsConnected T → physicalContinuum M T → travels M T) ↔
    (∀ Z, IsCompact Z → IsConnected Z → vol Z = 0 → physicalContinuum M Z → travels M Z) := by
  refine ⟨fun h Z a b _ => h Z a b,?_⟩
  intro h T c k p
  by_contra bad
  obtain ⟨Z,a,b,e,_,r,s⟩ := obstruction hm c k p bad le_rfl ENNReal.toReal_nonneg
  exact s (h Z a b e r)

#print axioms witness
#print axioms interval
#print axioms fixed_trace
#print axioms passage
#print axioms trace
#print axioms zero_test
#print axioms obstruction
#print axioms upgrade

end
end OrourkeSofa.Remote.ClassMax
