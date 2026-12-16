import RemoteMargins

/-!
# Transport with separate constraints on the two inner faces

There are four pairs of faces one unit apart. The other two pairs
of opposite normals both occur along the middle coordinate, in
opposite orders. Their effects on scaling have opposite signs.
-/

namespace OrourkeSofa.Remote.FaceTransfer

open Set Matrix Limit Clearance Distant Opposition Transfer Margins
noncomputable section

def lowInner (M : ℝ) (p : P) := max |p 1-(M+1)| (1-p 2)
def highInner (p : P) := max |1-p 1| (p 0)

def unitScore (M : ℝ) (p q : P) : ℝ :=
  min (lower M p 0 + upper M q 0) (min (p 1 + highInner q)
    (min (lowInner M p + (M+2-q 1)) (lower M p 2 + upper M q 2)))

def outerScore (M : ℝ) (p q : P) := p 1 + (M+2-q 1)
def crossScore (M : ℝ) (p q : P) := lowInner M p + highInner q

/-- The target has width 1-d and inner heights 1-d and M+1-b,
before dividing coordinates by its width. -/
def budget (M d b : ℝ) (p q : P) : Prop :=
  d ≤ unitScore M p q ∧ b+d ≤ outerScore M p q ∧ d-b ≤ crossScore M p q

def low (M b : ℝ) (p : P) : P :=
  ![lower M p 0, min (p 1) (lowInner M p+b), p 2]

def high (M d b : ℝ) (p : P) : P :=
  ![upper M p 0-d, min (M+2-p 1-(b+d)) (highInner p-d), upper M p 2-d]

def floorAt (M b : ℝ) (B : Set P) (g : MatrixPose) : P :=
  fun i => sInf ((fun x => low M b (applyPose g x) i) '' B)

def translate (w : ℝ) (u p : P) : P := fun i => (p i-u i)/w

def liftPose (M b w : ℝ) (B : Set P) (g : MatrixPose) : MatrixPose :=
  (g.1,translate w (floorAt M b B g) g.2)

variable {B : Set P} {p q u : P} {g t : MatrixPose} {M L d b w : ℝ}

theorem across (h : budget M d b p q) (i : Fin 3) :
    0 ≤ low M b p i + high M d b q i := by
  obtain ⟨h,h₀,h₁⟩ := h
  unfold unitScore at h
  obtain ⟨x,h⟩ := le_min_iff.mp h
  obtain ⟨a,h⟩ := le_min_iff.mp h
  obtain ⟨c,z⟩ := le_min_iff.mp h
  unfold outerScore at h₀
  unfold crossScore at h₁
  fin_cases i
  · change 0 ≤ lower M p 0 + (upper M q 0 - d)
    linarith
  · change 0 ≤ min (p 1) (lowInner M p+b) + min (M+2-q 1-(b+d)) (highInner q-d)
    rcases min_choice (p 1) (lowInner M p+b) with e|e <;>
      rcases min_choice (M+2-q 1-(b+d)) (highInner q-d) with f|f <;>
      rw [e,f] <;> linarith
  · change 0 ≤ p 2 + (upper M q 2 - d)
    change d ≤ p 2 + upper M q 2 at z
    linarith

theorem low_cont (M b : ℝ) : Continuous (low M b) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : P => max |p 0| (1-p 1))
    fun_prop
  · change Continuous (fun p : P => min (p 1) (max |p 1-(M+1)| (1-p 2)+b))
    fun_prop
  · exact continuous_apply 2

theorem lift_cont (M b w : ℝ) (hc : IsCompact B) : Continuous (liftPose M b w B) := by
  have f (i : Fin 3) : Continuous (fun g => floorAt M b B g i) :=
    hc.continuous_sInf (f:=fun g x => low M b (applyPose g x) i)
      ((continuous_apply i).comp ((low_cont M b).comp action_cont))
  exact continuous_fst.prodMk (continuous_pi (fun i =>
    (((continuous_apply i).comp continuous_snd).sub (f i)).div_const w))

theorem lift_apply (M b w : ℝ) (B : Set P) (g : MatrixPose) (x : P) :
    applyPose (liftPose M b w B g) (w⁻¹ • x) =
      translate w (floorAt M b B g) (applyPose g x) := by
  funext i
  simp only [applyPose,liftPose,translate,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

def balances (M d b : ℝ) (p u : P) : Prop :=
  ∀ i, u i ≤ low M b p i ∧ 0 ≤ high M d b p i + u i

theorem balance_point (hc : IsCompact B)
    (h : ∀ x ∈ B, ∀ y ∈ B, budget M d b (applyPose g x) (applyPose g y))
    {x : P} (hx : x ∈ B) : balances M d b (applyPose g x) (floorAt M b B g) := by
  intro i
  have c : IsCompact ((fun y => low M b (applyPose g y) i) '' B) :=
    hc.image ((continuous_apply i).comp ((low_cont M b).comp
      (action_cont.comp (continuous_const.prodMk continuous_id))))
  obtain ⟨y,hy,he⟩ := c.sInf_mem ((show B.Nonempty from ⟨x,hx⟩).image _)
  change low M b (applyPose g y) i = floorAt M b B g i at he
  refine ⟨csInf_le c.bddBelow ⟨x,hx,rfl⟩,?_⟩
  rw [← he,add_comm]
  exact across (h y hy x hx) i

theorem split (h : balances M d b p u) :
    u 1 ≤ p 1 ∧ u 1 ≤ lowInner M p+b ∧
      0 ≤ M+2-p 1-(b+d)+u 1 ∧ 0 ≤ highInner p-d+u 1 := by
  obtain ⟨a,c⟩ := h 1
  change u 1 ≤ min (p 1) (lowInner M p+b) at a
  change 0 ≤ min (M+2-p 1-(b+d)) (highInner p-d)+u 1 at c
  exact ⟨(le_min_iff.mp a).1,(le_min_iff.mp a).2,
    c.trans (add_le_add (min_le_left _ _) le_rfl),
    c.trans (add_le_add (min_le_right _ _) le_rfl)⟩

theorem legal_point (hm : 0 < M) (hl : 0 < L) (hw : 0 < w)
    (hd : d = 1-w) (he : b = M+1-w*(L+1))
    (hp : corridor M p) (h : balances M d b p u) : corridor L (translate w u p) := by
  obtain ⟨_,_,_,_,left,right⟩ := (corridor_iff_pos hm _).mp hp
  obtain ⟨y,c,a,f⟩ := split h
  obtain ⟨x,x'⟩ := h 0
  obtain ⟨z,z'⟩ := h 2
  change u 0 ≤ max |p 0| (1-p 1) at x
  change 0 ≤ 1-p 0-d+u 0 at x'
  change u 2 ≤ p 2 at z
  change 0 ≤ max |1-p 2| (p 1-(M+1))-d+u 2 at z'
  unfold lowInner at c
  unfold highInner at f
  have l : 0 ≤ p 0+ -u 0 ∨ 0 ≤ 1-p 1+(u 1-d) :=
    gate (left.imp_right sub_nonneg.mpr) (by linarith) (by linarith)
  have r : 0 ≤ p 1-(M+1)+(b-u 1) ∨ 0 ≤ 1-p 2+(u 2-d) :=
    gate (right.imp sub_nonneg.mpr sub_nonneg.mpr) (by linarith) (by linarith)
  rw [corridor_iff_pos hl]
  simp only [translate,Translation.Fits,div_le_iff₀ hw,le_div_iff₀ hw]
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    l.imp (fun h => by linarith) (fun h => by linarith),
    r.imp (fun h => by linarith) (fun h => by linarith)⟩

theorem entry_point (hm : 0 < M) (hw : 0 < w) (hd : d = 1-w)
    (hp : inlet p) (nonneg : 0 ≤ u 0) (h : balances M d b p u) : inlet (translate w u p) := by
  obtain ⟨a,_,_,c⟩ := split h
  obtain ⟨x,y,y',z,z'⟩ := hp
  obtain ⟨k,l⟩ := h 2
  change u 2 ≤ p 2 at k
  change 0 ≤ max |1-p 2| (p 1-(M+1))-d+u 2 at l
  unfold highInner at c
  rw [abs_of_nonneg (sub_nonneg.mpr y'),max_eq_left (by linarith)] at c
  rw [abs_of_nonneg (sub_nonneg.mpr z'),max_eq_left (by linarith)] at l
  simp only [inlet,translate,div_le_iff₀ hw,le_div_iff₀ hw]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exit_point (hm : 0 < M) (hw : 0 < w) (hd : d = 1-w)
    (he : b = M+1-w*(L+1)) (hp : outlet M p) (strong : 1 ≤ p 2)
    (h : balances M d b p u) : outlet L (translate w u p) := by
  obtain ⟨_,a,c,_⟩ := split h
  obtain ⟨x,x',y,y',z⟩ := hp
  obtain ⟨e,f⟩ := h 0
  change u 0 ≤ max |p 0| (1-p 1) at e
  change 0 ≤ 1-p 0-d+u 0 at f
  have t : u 2 ≤ p 2 := (h 2).1
  unfold lowInner at a
  rw [abs_of_nonneg (sub_nonneg.mpr y),max_eq_left (by linarith)] at a
  rw [abs_of_nonneg x,max_eq_left (by linarith)] at e
  simp only [outlet,translate,div_le_iff₀ hw,le_div_iff₀ hw]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem lift_passage (hm : 0 < M) (hl : 0 < L) (hw : 0 < w)
    (hd : d = 1-w) (he : b = M+1-w*(L+1)) (hc : IsCompact B)
    (ha : enters B g) (hz : exits M B t) (hs : ∀ x ∈ B, 1 ≤ applyPose t x 2)
    (γ : Path g t) (hγ : ∀ s, γ s ∈ legal M B)
    (hb : ∀ s x, x ∈ B → ∀ y ∈ B, budget M d b (applyPose (γ s) x) (applyPose (γ s) y)) :
    travels L (copyAt w⁻¹ B) := by
  have h (s) (x) (hx : x ∈ B) := balance_point hc (hb s) hx
  refine ⟨liftPose M b w B g,liftPose M b w B t,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [lift_apply]
    have h₀ : 0 ≤ floorAt M b B g 0 := by
      apply le_csInf ((show B.Nonempty from ⟨x,hx⟩).image _)
      rintro _ ⟨y,hy,rfl⟩
      exact le_max_of_le_left (abs_nonneg _)
    exact entry_point hm hw hd (ha x hx) h₀ (by simpa using h 0 x hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [lift_apply]
    exact exit_point hm hw hd he (hz x hx) (hs x hx) (by simpa using h 1 x hx)
  · have path : JoinedIn (range γ) g t := ⟨γ,fun s => mem_range_self s⟩
    refine (path.map (lift_cont M b w hc).continuousOn).mono ?_
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    refine ⟨(hγ s).1,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [lift_apply]
    exact legal_point hm hl hw hd he ((hγ s).2 x hx) (h s x hx)

#print axioms across
#print axioms low_cont
#print axioms lift_cont
#print axioms lift_apply
#print axioms balance_point
#print axioms split
#print axioms legal_point
#print axioms entry_point
#print axioms exit_point
#print axioms lift_passage

end
end OrourkeSofa.Remote.FaceTransfer
