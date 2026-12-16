import RemoteFaceDiagonals

/-!
# Three right-angle wedges suffice in each frame

Each of the two corner clauses needs its own witness. The third
witness supplies the remaining outer bounds. They can all be
chosen using the same twelve face-diagonal directions.
-/

namespace OrourkeSofa.Remote.Wedges

open Set Matrix Filter Topology FaceDiagonals
noncomputable section

variable {B T : Set P} {x p k : P} {R : Mat} {i j : Fin 3}

def seen (B : Set P) (x : P) (R : Mat) (i j : Fin 3) :=
  ∃ p ∈ B, (R *ᵥ p) i < (R *ᵥ x) i ∧ (R *ᵥ x) j < (R *ᵥ p) j

def core (B : Set P) := {x | ∀ R ∈ SO, seen B x R 0 1 ∧ seen B x R 1 2 ∧ seen B x R 2 0}

theorem open_seen (B : Set P) (i j : Fin 3) :
    IsOpen {p : P × Mat | seen B p.1 p.2 i j} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨a,ha,b,c⟩
  have f : Continuous (fun p : P × Mat => p.2 *ᵥ a) :=
    continuous_snd.matrix_mulVec continuous_const
  have g : Continuous (fun p : P × Mat => p.2 *ᵥ p.1) :=
    continuous_snd.matrix_mulVec continuous_fst
  have l := isOpen_lt ((continuous_apply i).comp f) ((continuous_apply i).comp g)
  have h := isOpen_lt ((continuous_apply j).comp g) ((continuous_apply j).comp f)
  filter_upwards [l.mem_nhds b,h.mem_nhds c] with q u v
  exact ⟨a,ha,u,v⟩

theorem opened (B : Set P) : IsOpen (core B) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have s : {x} ×ˢ {A : Mat | A ∈ SO} ⊆ {p : P × Mat | seen B p.1 p.2 0 1 ∧
      seen B p.1 p.2 1 2 ∧ seen B p.1 p.2 2 0} := by
    rintro ⟨_,R⟩ ⟨rfl,hR⟩
    exact hx R hR
  obtain ⟨U,V,u,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    CompactFamily.rotations ((open_seen B 0 1).inter
      ((open_seen B 1 2).inter (open_seen B 2 0))) s
  filter_upwards [u.mem_nhds (i (mem_singleton x))] with y hy R hR
  exact k (show (y,R) ∈ U ×ˢ V from ⟨hy,j hR⟩)

theorem witness {g : MatrixPose} (h : seen B x g.1 i j) :
    ∃ p ∈ B, (applyPose g p) i < (applyPose g x) i ∧ (applyPose g x) j < (applyPose g p) j := by
  obtain ⟨p,b,c,d⟩ := h
  exact ⟨p,b,add_lt_add_left c _,add_lt_add_left d _⟩

theorem point {g : MatrixPose} {M : ℝ} (hg : g.1 ∈ SO) (hm : 0 < M) (hx : x ∈ B ∪ core B) :
    (enters B g → inlet (applyPose g x)) ∧
    (exits M B g → outlet M (applyPose g x)) ∧
    (g ∈ legal M B → corridor M (applyPose g x)) := by
  rcases hx with h|h
  · exact ⟨fun e => e x h,fun e => e x h,fun e => e.2 x h⟩
  obtain ⟨a,b,c⟩ := h g.1 hg
  obtain ⟨u,hu,f,g₁⟩ := witness (g:=g) a
  obtain ⟨v,hv,j,l⟩ := witness (g:=g) b
  obtain ⟨w,hw,m,n⟩ := witness (g:=g) c
  refine ⟨fun e => ⟨n.le.trans (e _ hw).1,(e _ hv).2.1.trans j.le,
    g₁.le.trans (e _ hu).2.2.1,(e _ hw).2.2.2.1.trans m.le,l.le.trans (e _ hv).2.2.2.2⟩,
    fun e => ⟨(e _ hu).1.trans f.le,n.le.trans (e _ hw).2.1,(e _ hv).2.2.1.trans j.le,
    g₁.le.trans (e _ hu).2.2.2.1,(e _ hw).2.2.2.2.trans m.le⟩,fun e => ?_⟩
  obtain ⟨_,_,z,_,r,_⟩ := (corridor_iff_pos hm _).mp (e.2 _ hu)
  obtain ⟨_,y,_,_,_,s⟩ := (corridor_iff_pos hm _).mp (e.2 _ hv)
  obtain ⟨o,_,_,d,_,_⟩ := (corridor_iff_pos hm _).mp (e.2 _ hw)
  exact (corridor_iff_pos hm _).mpr ⟨n.le.trans o,y.trans j.le,g₁.le.trans z,d.trans m.le,
    r.imp (fun e => e.trans f.le) (fun e => g₁.le.trans e),
    s.imp (fun e => e.trans j.le) (fun e => l.le.trans e)⟩

theorem inherit_all (h : T ⊆ B ∪ core B) : PoseClass.keeps B T :=
  fun _ hm => ⟨fun _ e => ⟨e.1,fun _ i => (point e.1 hm (h i)).2.2 e⟩,
    fun _ a e _ i => (point a hm (h i)).1 e,fun _ a e _ i => (point a hm (h i)).2.1 e⟩

def cone (k x p : P) := ∃ t : ℝ, 0 < t ∧ sqDist (x+t • k) p ≤ (t/5)^2

def cones (B : Set P) := {x | ∀ k, faceStep k → ∃ p ∈ B, cone k x p}

theorem rows (h : R ∈ SO) (i j : Fin 3) :
    R i ⬝ᵥ R j = if i = j then 1 else 0 := by
  change (R * Rᵀ) i j = _
  rw [right_rot h,Matrix.one_apply]

theorem select (h : R ∈ SO) (e : i ≠ j) :
    ∃ k, faceStep k ∧ 1/5 < -(R *ᵥ k) i ∧ 1/5 < (R *ᵥ k) j := by
  obtain ⟨v,b,s,t⟩ := FaceDiagonals.choose (a := -R i) (b := R j)
    (by simp [rows h]) (by simp [rows h]) (by simp [rows h,e])
  rw [neg_dotProduct] at s
  exact ⟨v,b,fifth.trans_le s,fifth.trans_le t⟩

theorem enclosing (h : R ∈ SO) (hx : x ∈ cones B) (e : i ≠ j) : seen B x R i j := by
  obtain ⟨k,f,g,l⟩ := select h e
  obtain ⟨p,b,t,a,v⟩ := hx k f
  have z : sqDist 0 (p-(x+t • k)) ≤ (t/5)^2 := by
    simpa only [sqDist,Pi.zero_apply,Pi.sub_apply,sub_zero] using v
  have d (i : Fin 3) : |(R *ᵥ p) i - ((R *ᵥ x) i + t*(R *ᵥ k) i)| ≤ t/5 := by
    simpa [mulVec_sub,mulVec_add,mulVec_smul] using Clamp.rotated_bound (g:=(R,0)) (by positivity) z h i
  exact ⟨p,b,by linarith [(abs_le.mp (d i)).2,mul_lt_mul_of_pos_left g a],
    by linarith [(abs_le.mp (d j)).1,mul_lt_mul_of_pos_left l a]⟩

theorem sufficient (B : Set P) : cones B ⊆ core B :=
  fun _ hx _ h => ⟨enclosing h hx (by decide),enclosing h hx (by decide),enclosing h hx (by decide)⟩

#print axioms open_seen
#print axioms opened
#print axioms witness
#print axioms point
#print axioms inherit_all
#print axioms rows
#print axioms select
#print axioms enclosing
#print axioms sufficient

end
end OrourkeSofa.Remote.Wedges
