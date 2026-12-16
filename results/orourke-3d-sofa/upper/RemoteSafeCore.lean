import RemoteGrow
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# An open set of safe material points shared by all poses

In each rotated frame look for two points of B bracketing the proposed
point in the order (+x, -y, +z). Both reentrant wall tests survive.
The set of such points is open and contains almost all of B. The
exceptional set is independent of the motion and even of the gap.
-/

namespace OrourkeSofa.Remote.SafeCore

open Set Matrix MeasureTheory TopologicalSpace Topology Filter
open scoped Pointwise
noncomputable section

variable {B : Set P} {R : Mat} {x a b : P} {M : ℝ}

def below (x y : P) : Prop := x 0 < y 0 ∧ y 1 < x 1 ∧ x 2 < y 2

def brackets (B : Set P) (x : P) (R : Mat) :=
  ∃ a ∈ B, ∃ b ∈ B, below (R *ᵥ a) (R *ᵥ x) ∧ below (R *ᵥ x) (R *ᵥ b)

def core (B : Set P) := {x | ∀ R ∈ SO, brackets B x R}

theorem order_open {X : Type*} [TopologicalSpace X] {f g : X → P}
    (hf : Continuous f) (hg : Continuous g) : IsOpen {x | below (f x) (g x)} :=
  (isOpen_lt ((continuous_apply 0).comp hf) ((continuous_apply 0).comp hg)).inter
    ((isOpen_lt ((continuous_apply 1).comp hg) ((continuous_apply 1).comp hf)).inter
      (isOpen_lt ((continuous_apply 2).comp hf) ((continuous_apply 2).comp hg)))

theorem bracket_open (B : Set P) : IsOpen {p : P × Mat | brackets B p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨a,ha,b,hb,c,d⟩
  have f (y : P) : Continuous (fun p : P × Mat => p.2 *ᵥ y) :=
    continuous_snd.matrix_mulVec continuous_const
  have g : Continuous (fun p : P × Mat => p.2 *ᵥ p.1) :=
    continuous_snd.matrix_mulVec continuous_fst
  filter_upwards [(order_open (f a) g).mem_nhds c,(order_open g (f b)).mem_nhds d] with q u v
  exact ⟨a,ha,b,hb,u,v⟩

theorem opened (B : Set P) : IsOpen (core B) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  have s : {x} ×ˢ {R : Mat | R ∈ SO} ⊆ {p : P × Mat | brackets B p.1 p.2} := by
    rintro ⟨_,R⟩ ⟨rfl,hR⟩
    exact hx R hR
  obtain ⟨U,V,u,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    CompactFamily.rotations (bracket_open B) s
  filter_upwards [u.mem_nhds (i (mem_singleton x))] with y hy R hR
  exact k (show (y,R) ∈ U ×ˢ V from ⟨hy,j hR⟩)

/-- For each direction, almost every material point sees another
material point in that direction at a reciprocal integer distance. -/
theorem ray (hc : IsCompact B) (d : P) :
    ∀ᵐ x ∂volume, x ∈ B → ∃ n : ℕ, x + (1/((n:ℝ)+1)) • d ∈ B := by
  let f (n : ℕ) := (1/((n:ℝ)+1)) • d
  let E := B \ ⋃ n, (fun x => x+f n) ⁻¹' B
  have m : MeasurableSet E := hc.measurableSet.diff (MeasurableSet.iUnion fun n =>
    hc.measurableSet.preimage (continuous_id.add continuous_const).measurable)
  have z : volume E = 0 := by
    by_contra h
    have sub := Measure.sub_mem_nhds_zero_of_addHaar_pos volume E m (pos_of_ne_zero h)
    have t : Tendsto f atTop (𝓝 0) := by
      have a : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
      simpa [f] using ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop a).smul_const d
    have c : ∀ᶠ n in atTop, f n ∈ E - E := t sub
    obtain ⟨n,hn⟩ := c.exists
    obtain ⟨p,hp,q,hq,e⟩ := Set.mem_sub.mp hn
    apply hq.2
    refine mem_iUnion.mpr ⟨n,?_⟩
    change q + f n ∈ B
    rw [← e,show q+(p-q)=p by abel]
    exact hp.1
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp z] with p hp h
  by_contra miss
  exact hp ⟨h,fun k => miss (mem_iUnion.mp k)⟩

theorem direction (h : R ∈ SO) :
    ∃ k, below 0 (R *ᵥ denseSeq P k) := by
  apply (denseRange_denseSeq P).exists_mem_open (order_open continuous_const (rot_continuous R))
  refine ⟨Rᵀ *ᵥ ![1,-1,1],?_⟩
  simp [mulVec_mulVec,right_rot h,below]

theorem advanced (h : below 0 (R *ᵥ a)) {r : ℝ} (hr : 0 < r) :
    below (R *ᵥ x) (R *ᵥ (x+r • a)) ∧ below (R *ᵥ (x+r • -a)) (R *ᵥ x) := by
  simp only [below,Pi.zero_apply] at h
  have i := mul_pos hr h.1
  have j := mul_neg_of_pos_of_neg hr h.2.1
  have k := mul_pos hr h.2.2
  simp only [below,mulVec_add,mulVec_smul,mulVec_neg,Pi.add_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul,mul_neg]
  exact ⟨⟨by linarith,by linarith,by linarith⟩,by constructor <;> [linarith; constructor <;> linarith]⟩

theorem full (hc : IsCompact B) : ∀ᵐ x ∂volume, x ∈ B → x ∈ core B := by
  filter_upwards [ae_all_iff.mpr (fun k => ray hc (denseSeq P k)),
    ae_all_iff.mpr (fun k => ray hc (-denseSeq P k))] with x hp hn hx R h
  obtain ⟨k,hk⟩ := direction h
  obtain ⟨m,i⟩ := hp k hx
  obtain ⟨n,j⟩ := hn k hx
  exact ⟨_,j,_,i,(advanced (x:=x) hk (show 0 < 1/((n:ℝ)+1) by positivity)).2,
    (advanced (x:=x) hk (show 0 < 1/((m:ℝ)+1) by positivity)).1⟩

theorem shifted (h : below a b) (t : P) : below (a+t) (b+t) :=
  ⟨add_lt_add_left h.1 _,add_lt_add_left h.2.1 _,add_lt_add_left h.2.2 _⟩

theorem preserves (l : below a x) (u : below x b) (hm : 0 < M) :
    (inlet a → inlet b → inlet x) ∧
    (outlet M a → outlet M b → outlet M x) ∧
    (corridor M a → corridor M b → corridor M x) := by
  refine ⟨fun i j => ⟨u.1.le.trans j.1,j.2.1.trans u.2.1.le,l.2.1.le.trans i.2.2.1,
    i.2.2.2.1.trans l.2.2.le,u.2.2.le.trans j.2.2.2.2⟩,
    fun i j => ⟨i.1.trans l.1.le,u.1.le.trans j.2.1,j.2.2.1.trans u.2.1.le,
      l.2.1.le.trans i.2.2.2.1,i.2.2.2.2.trans l.2.2.le⟩,?_⟩
  simp only [corridor_iff_pos hm]
  rintro ⟨_,_,p,q,r,_⟩ ⟨s,t,_,_,_,v⟩
  exact ⟨u.1.le.trans s,t.trans u.2.1.le,l.2.1.le.trans p,q.trans l.2.2.le,
    r.imp (fun e => e.trans l.1.le) (fun e => l.2.1.le.trans e),
    v.imp (fun e => e.trans u.2.1.le) (fun e => u.2.2.le.trans e)⟩

theorem inherit_at {g : MatrixPose} (hg : g.1 ∈ SO) (hm : 0 < M) (hx : x ∈ B ∪ core B) :
    (enters B g → inlet (applyPose g x)) ∧
    (exits M B g → outlet M (applyPose g x)) ∧
    (g ∈ legal M B → corridor M (applyPose g x)) := by
  rcases hx with h|h
  · exact ⟨fun e => e x h,fun e => e x h,fun e => e.2 x h⟩
  obtain ⟨p,hp,q,hq,a,b⟩ := h g.1 hg
  obtain ⟨i,j,k⟩ := preserves (shifted a g.2) (shifted b g.2) hm
  exact ⟨fun e => i (e _ hp) (e _ hq),fun e => j (e _ hp) (e _ hq),
    fun e => k (e.2 _ hp) (e.2 _ hq)⟩

variable {T : Set P}

theorem inherits (hm : 0 < M) (h : T ⊆ B ∪ core B) :
    legal M B ⊆ legal M T ∧
    (∀ g : MatrixPose, g.1 ∈ SO → enters B g → enters T g) ∧
    ∀ g : MatrixPose, g.1 ∈ SO → exits M B g → exits M T g :=
  ⟨fun _ e => ⟨e.1,fun _ i => (inherit_at e.1 hm (h i)).2.2 e⟩,
    fun _ a e _ i => (inherit_at a hm (h i)).1 e,fun _ a e _ i => (inherit_at a hm (h i)).2.1 e⟩

theorem passage (hm : 0 < M) (h : T ⊆ B ∪ core B) (pass : travels M B) : travels M T := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  obtain ⟨a,i,j⟩ := inherits hm h
  exact ⟨g,t,i _ path.source_mem.1 en,j _ path.target_mem.1 ex,path.mono a⟩

theorem trace (hm : 0 < M) (h : T ⊆ B ∪ core B) (pass : Limit.physicalContinuum M B) :
    Limit.physicalContinuum M T := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  obtain ⟨a,i,j⟩ := inherits hm h
  refine ⟨g,t,i _ path.left.1 en,j _ path.right.1 ex,?_⟩
  obtain ⟨K,hk,c,sub,f,l⟩ := path
  exact ⟨K,hk,c,sub.trans a,f,l⟩

#print axioms order_open
#print axioms bracket_open
#print axioms opened
#print axioms ray
#print axioms direction
#print axioms advanced
#print axioms full
#print axioms shifted
#print axioms preserves
#print axioms inherit_at
#print axioms inherits
#print axioms passage
#print axioms trace

end
end OrourkeSofa.Remote.SafeCore
