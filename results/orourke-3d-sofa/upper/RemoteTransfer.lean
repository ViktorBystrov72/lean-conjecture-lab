import ConjectureLab.Orourke.Distant

/-!
# Transferring physical passages to a target with just enough total height

The source needs a gap longer than the diameter bound D. In the
target it is enough for the *outer* height N + 2 to be at least D.
The moving frame need not start at the identity.
-/

namespace OrourkeSofa.Remote.Transfer

open Set Matrix Translation RemoteNormalization Distant Limit
noncomputable section

variable {B : Set P} {M N D : ℝ} {g : MatrixPose}

def heights (B : Set P) (g : MatrixPose) := (fun p => applyPose g p 1) '' B
def lo (B : Set P) (g : MatrixPose) := sInf (heights B g)
def hi (B : Set P) (g : MatrixPose) := sSup (heights B g)

theorem height_data (hc : IsCompact B) (hb : B.Nonempty) (g : MatrixPose) :
    lo B g ∈ heights B g ∧ hi B g ∈ heights B g ∧
    ∀ p ∈ B, applyPose g p 1 ∈ Icc (lo B g) (hi B g) := by
  have compact : IsCompact (heights B g) :=
    hc.image ((continuous_apply 1).comp
      (Opposition.action_cont.comp (continuous_const.prodMk continuous_id)))
  exact ⟨compact.sInf_mem (hb.image _), compact.sSup_mem (hb.image _),
    fun p hp => ⟨csInf_le compact.bddBelow ⟨p,hp,rfl⟩,
      le_csSup compact.bddAbove ⟨p,hp,rfl⟩⟩⟩

theorem span_bound (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (hg : g.1 ∈ SO) : hi B g-lo B g ≤ D := by
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩,_⟩ := height_data hc hb g
  have he := hd p hp q hq
  rw [← rotation_rigid hg, sqDist] at he
  rw [← ep,← eq]
  simp only [applyPose,Pi.add_apply,add_sub_add_right_eq_sub]
  apply le_of_sq_le_sq _ pos
  linarith only [he, sq_nonneg ((g.1 *ᵥ q) 0-(g.1 *ᵥ p) 0),
    sq_nonneg ((g.1 *ᵥ q) 2-(g.1 *ᵥ p) 2)]

def change (B : Set P) (M N D : ℝ) (g : MatrixPose) : ℝ :=
  -lo B g + phase M D (lo B g) * (N+2-(hi B g-lo B g))

def place (B : Set P) (M N D : ℝ) (g : MatrixPose) : MatrixPose :=
  (g.1, g.2 + ![0,change B M N D g,0])

theorem place_cont (hc : IsCompact B) (M N D : ℝ) : Continuous (place B M N D) := by
  have l : Continuous (lo B) := hc.continuous_sInf (f:=fun g p => applyPose g p 1)
    ((continuous_apply 1).comp Opposition.action_cont)
  have h : Continuous (hi B) := hc.continuous_sSup (f:=fun g p => applyPose g p 1)
    ((continuous_apply 1).comp Opposition.action_cont)
  have t : Continuous (fun g => phase M D (lo B g)) :=
    continuous_const.max (continuous_const.min ((l.sub continuous_const).div_const _))
  have c : Continuous (change B M N D) := l.neg.add (t.mul (continuous_const.sub (h.sub l)))
  refine continuous_fst.prodMk (continuous_snd.add (continuous_pi ?_))
  intro i
  fin_cases i
  · exact continuous_const
  · exact c
  · exact continuous_const

theorem place_apply (B : Set P) (M N D : ℝ) (g : MatrixPose) (p : P) :
    applyPose (place B M N D g) p =
      applyPose g p + ![0,change B M N D g,0] := by
  simp only [applyPose,place,add_assoc]

theorem walls (hM : 0 < M) (p : P) : corridor M p ↔ Fits M (p 0) (p 1) (p 2) :=
  corridor_iff_pos hM p

theorem place_legal (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (target : 0 < N) (room : D ≤ N+2)
    (hg : g ∈ legal M B) : place B M N D g ∈ legal N B := by
  have span := span_bound hc hb hd pos hg.1
  obtain ⟨⟨a,ha,ea⟩,⟨b,hb',eb⟩,bounds⟩ := height_data hc hb g
  have source := lt_of_le_of_lt pos gap
  have bot : 0 ≤ lo B g := ea ▸ ((walls source _).mp (hg.2 a ha)).2.1
  have top : hi B g ≤ M+2 := eb ▸ ((walls source _).mp (hg.2 b hb')).2.2.1
  have spare : 0 ≤ N+2-(hi B g-lo B g) := by linarith
  obtain ⟨l,h⟩ := phase_bounds M D (lo B g)
  refine ⟨hg.1,?_⟩
  intro p hp
  obtain ⟨x,_,_,z,u,v⟩ := (walls source _).mp (hg.2 p hp)
  obtain ⟨low,high⟩ := bounds p hp
  apply (walls target _).mpr
  rw [place_apply]
  change Fits N (applyPose g p 0+0) (applyPose g p 1+change B M N D g) (applyPose g p 2+0)
  rw [add_zero,add_zero]
  unfold change
  refine ⟨x,by linarith [mul_nonneg l spare],by linarith [mul_le_mul_of_nonneg_right h spare],
    z,?_,?_⟩
  · rcases u with u|u
    · exact Or.inl u
    · right
      rw [phase_entry gap (low.trans u),zero_mul]
      linarith
  · rcases v with v|v
    · left
      rw [phase_exit gap span (v.trans high),one_mul]
      linarith
    · exact Or.inr v

theorem place_ends (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (target : 0 < N) (room : D ≤ N+2)
    {g t : MatrixPose} (hg : g ∈ legal M B) (ht : t ∈ legal M B)
    (entry : enters B g) (exit : exits M B t) :
    enters B (place B M N D g) ∧ exits N B (place B M N D t) := by
  have leg := fun {q} (h : q ∈ legal M B) => place_legal hc hb hd pos gap target room h
  constructor
  · intro p hp
    obtain ⟨hx,_,hy,_,hz⟩ := entry p hp
    obtain ⟨⟨a,ha,ea⟩,_,b⟩ := height_data hc hb g
    have h := (walls target _).mp ((leg hg).2 p hp)
    refine ⟨?_,h.2.1,?_,h.2.2.2.1,?_⟩
    · rw [place_apply]
      exact (add_zero (applyPose g p 0)).le.trans hx
    · rw [place_apply]
      change applyPose g p 1+change B M N D g ≤ 1
      unfold change
      rw [phase_entry gap ((b p hp).1.trans hy),zero_mul]
      linarith [(entry a ha).2.1]
    · rw [place_apply]
      exact (add_zero (applyPose g p 2)).le.trans hz
  · intro p hp
    obtain ⟨hx,_,hy,_,_⟩ := exit p hp
    obtain ⟨_,⟨a,ha,ea⟩,b⟩ := height_data hc hb t
    have h := (walls target _).mp ((leg ht).2 p hp)
    refine ⟨?_,h.1,?_,h.2.2.1,h.2.2.2.1⟩
    · rw [place_apply]
      exact hx.trans (add_zero (applyPose t p 0)).ge
    · rw [place_apply]
      change N+1 ≤ applyPose t p 1+change B M N D t
      unfold change
      rw [phase_exit gap (span_bound hc hb hd pos ht.1) (hy.trans (b p hp).2),one_mul]
      linarith [(exit a ha).2.2.2.1]

theorem transfer (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (target : 0 < N) (room : D ≤ N+2)
    (pass : travels M B) : travels N B := by
  obtain ⟨g,t,entry,exit,path⟩ := pass
  have ends := place_ends hc hb hd pos gap target room
    (Spans.of_path path).left (Spans.of_path path).right entry exit
  refine ⟨_,_,ends.1,ends.2,(path.map (place_cont hc M N D).continuousOn).mono ?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact place_legal hc hb hd pos gap target room hu

theorem transfer_connected (hc : IsCompact B) (hb : B.Nonempty) (hd : diameterSqLE B (D^2))
    (pos : 0 ≤ D) (gap : D < M) (target : 0 < N) (room : D ≤ N+2)
    (pass : physicalContinuum M B) : physicalContinuum N B := by
  obtain ⟨g,t,entry,exit,path⟩ := pass
  have ends := place_ends hc hb hd pos gap target room path.left path.right entry exit
  exact ⟨_,_,ends.1,ends.2,path.map (place_cont hc M N D).continuousOn
    (fun _ h => place_legal hc hb hd pos gap target room h)⟩

/-- No numerical volume hypothesis or finite cover enters this direction. -/
theorem from_distant (hc : IsCompact B) (hb : IsConnected B) (source : 6 ≤ M)
    (target : Real.sqrt 33 - 2 ≤ N) (pass : travels M B) : travels N B := by
  have hd := physical_diameter source hc hb pass
  have hn : 2 < Real.sqrt 33 := by norm_num [Real.lt_sqrt]
  have e : diameterSqLE B (Real.sqrt 33 ^ 2) := by
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
  exact transfer hc hb.nonempty e (Real.sqrt_nonneg _) (gap_length source)
    (by linarith) (by linarith) pass

theorem to_four (hc : IsCompact B) (hb : IsConnected B) (source : 6 ≤ M)
    (pass : travels M B) : travels 4 B :=
  from_distant hc hb source (by linarith [gap_length (le_refl (6:ℝ))]) pass

theorem volume_inclusion (target : Real.sqrt 33 - 2 ≤ N) :
    physicalVolumes 6 ⊆ physicalVolumes N := by
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,from_distant hc hb le_rfl target pass,rfl⟩

theorem series_lower (target : Real.sqrt 33 - 2 ≤ N)
    {u : ℝ} (ub : u ∈ upperBounds (physicalVolumes N)) : V ≤ u :=
  (distant_turns (M:=6) le_rfl).1.2 (fun _ h => ub (volume_inclusion target h))

/- A crude uniform bound at each positive gap makes the comparison an
inequality of real suprema even without the large-volume exclusion. -/
theorem rigid_pose (hg : g.1 ∈ SO) (p q : P) :
    sqDist (applyPose g p) (applyPose g q) = sqDist p q := by
  rw [← rotation_rigid hg p q]
  simp only [sqDist,applyPose,Pi.add_apply,add_sub_add_right_eq_sub]

def midError (p q r : P) := 2*sqDist p r+2*sqDist q r-sqDist p q

theorem error_formula (p q r : P) :
    midError p q r =
    (2*r 0-p 0-q 0)^2+(2*r 1-p 1-q 1)^2+(2*r 2-p 2-q 2)^2 := by
  unfold midError sqDist
  ring

theorem station_near {p r : P} (hp : inlet p) (hr : inlet r)
    {d : ℝ} (span : (r 0-p 0)^2 ≤ d/4) : sqDist p r ≤ d/4+2 := by
  obtain ⟨_,p₀,p₁,p₂,p₃⟩ := hp
  obtain ⟨_,r₀,r₁,r₂,r₃⟩ := hr
  have y : |r 1-p 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have z : |r 2-p 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  unfold sqDist
  linarith only [span,sq_coord y,sq_coord z]

theorem material_mid (hb : IsConnected B) (hg : g.1 ∈ SO) (en : enters B g)
    {p q : P} (hp : p ∈ B) (hq : q ∈ B) :
    ∃ r ∈ B, midError p q r ≤ 8 ∧
      sqDist p r ≤ sqDist p q/4+2 ∧ sqDist q r ≤ sqDist p q/4+2 := by
  let x (r : P) := applyPose g r 0
  have cont : Continuous x := (continuous_apply 0).comp
    (Opposition.action_cont.comp (continuous_const.prodMk continuous_id))
  have mid : (x p+x q)/2 ∈ x '' B := by
    have h := hb.isPreconnected.image x cont.continuousOn
    rcases le_total (x p) (x q) with e|e
    · exact h.ordConnected.out (mem_image_of_mem x hp) (mem_image_of_mem x hq)
        ⟨by linarith,by linarith⟩
    · exact h.ordConnected.out (mem_image_of_mem x hq) (mem_image_of_mem x hp)
        ⟨by linarith,by linarith⟩
  obtain ⟨r,hr,eq⟩ := mid
  unfold x at eq
  have span : (applyPose g q 0-applyPose g p 0)^2 ≤ sqDist p q := by
    rw [← rigid_pose hg p q,sqDist]
    linarith only [sq_nonneg (applyPose g q 1-applyPose g p 1),
      sq_nonneg (applyPose g q 2-applyPose g p 2)]
  have left : (applyPose g r 0-applyPose g p 0)^2 ≤ sqDist p q/4 := by
    rw [eq]
    linarith only [span]
  have right : (applyPose g r 0-applyPose g q 0)^2 ≤ sqDist p q/4 := by
    rw [eq]
    linarith only [span]
  refine ⟨r,hr,?_,?_,?_⟩
  case refine_2 =>
    rw [← rigid_pose hg p r]
    exact station_near (en p hp) (en r hr) left
  case refine_3 =>
    rw [← rigid_pose hg q r]
    exact station_near (en q hq) (en r hr) right
  have he : midError p q r = midError (applyPose g p) (applyPose g q) (applyPose g r) := by
    simp only [midError,rigid_pose hg]
  rw [he,error_formula]
  obtain ⟨_,p₀,p₁,p₂,p₃⟩ := en p hp
  obtain ⟨_,q₀,q₁,q₂,q₃⟩ := en q hq
  obtain ⟨_,r₀,r₁,r₂,r₃⟩ := en r hr
  have h₀ : 2*applyPose g r 0-applyPose g p 0-applyPose g q 0 = 0 := by linarith
  have h₁ : |2*applyPose g r 1-applyPose g p 1-applyPose g q 1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have h₂ : |2*applyPose g r 2-applyPose g p 2-applyPose g q 2| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [h₀]
  linarith only [sq_coord h₁,sq_coord h₂]

theorem equal_projections {p q r : P} (hp : corridor M p) (hq : corridor M q)
    (hr : corridor M r) (hm : 0 < M) (mid : midError p q r ≤ 8)
    (eq : |q 0-p 0| = |q 2-p 2|) : sqDist p q ≤ (M+2)^2+50 := by
  obtain ⟨px,py,py',pz,_⟩ := (walls hm _).mp hp
  obtain ⟨qx,qy,qy',qz,_⟩ := (walls hm _).mp hq
  have dy : |q 1-p 1| ≤ M+2 := by rw [abs_le]; constructor <;> linarith
  have bound : |q 0-p 0| ≤ 5 := by
    rw [error_formula] at mid
    have a : |2*r 0-p 0-q 0| ≤ 3 := by
      nlinarith [sq_abs (2*r 0-p 0-q 0),sq_nonneg (2*r 1-p 1-q 1),sq_nonneg (2*r 2-p 2-q 2)]
    have b : |2*r 2-p 2-q 2| ≤ 3 := by
      nlinarith [sq_abs (2*r 2-p 2-q 2),sq_nonneg (2*r 1-p 1-q 1),sq_nonneg (2*r 0-p 0-q 0)]
    have split : 0 ≤ r 0 ∨ r 2 ≤ 1 := by
      rcases hr with e|e|e
      · exact Or.inr e.2.2.2.2
      · exact Or.inl e.1
      · exact Or.inl e.1
    rcases split with e|e
    · rw [abs_le] at a ⊢
      constructor <;> linarith
    · rw [eq,abs_le]
      rw [abs_le] at b
      constructor <;> linarith
  have bound' : |q 2-p 2| ≤ 5 := eq ▸ bound
  unfold sqDist
  linarith only [sq_coord bound,sq_coord bound',sq_coord dy]

theorem crude_connected (hb : IsConnected B) (hm : 0 < M) (pass : physicalContinuum M B) :
    diameterSqLE B ((M+2)^2+50) := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  have hg := path.left
  have ht := path.right
  obtain ⟨K,_,conn,sub,i,j⟩ := path
  intro p hp q hq
  obtain ⟨r,hr,mid,_,_⟩ := material_mid hb hg.1 en hp hq
  let d (i : Fin 3) (u : MatrixPose) := |applyPose u q i-applyPose u p i|
  have cd (i) : Continuous (d i) := by
    have c (a : P) : Continuous (fun u => applyPose u a i) := (continuous_apply i).comp
      (Opposition.action_cont.comp (continuous_id.prodMk (continuous_const (y:=a))))
    exact ((c q).sub (c p)).abs
  by_contra! big
  have h₀ : d 2 g ≤ d 0 g := by
    by_contra! e
    obtain ⟨_,p₀,p₁,p₂,p₃⟩ := en p hp
    obtain ⟨_,q₀,q₁,q₂,q₃⟩ := en q hq
    have y : |applyPose g q 1-applyPose g p 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have z : d 2 g ≤ 1 := by unfold d; rw [abs_le]; constructor <;> linarith
    rw [← rigid_pose hg.1 p q,sqDist] at big
    linarith only [big,sq_coord y,sq_coord z,sq_coord (e.le.trans z),sq_nonneg (M+2)]
  have h₁ : d 0 t ≤ d 2 t := by
    by_contra! e
    obtain ⟨p₀,p₁,p₂,p₃,_⟩ := ex p hp
    obtain ⟨q₀,q₁,q₂,q₃,_⟩ := ex q hq
    have y : |applyPose t q 1-applyPose t p 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have x : d 0 t ≤ 1 := by unfold d; rw [abs_le]; constructor <;> linarith
    rw [← rigid_pose ht.1 p q,sqDist] at big
    linarith only [big,sq_coord y,sq_coord x,sq_coord (e.le.trans x),sq_nonneg (M+2)]
  obtain ⟨u,hu',hl,hh⟩ := isPreconnected_closed_iff.mp conn.isPreconnected _ _
    (isClosed_le (cd 2) (cd 0)) (isClosed_le (cd 0) (cd 2))
    (fun w _ => le_total (d 2 w) (d 0 w)) ⟨g,i,h₀⟩ ⟨t,j,h₁⟩
  have hu := sub hu'
  have err : midError (applyPose u p) (applyPose u q)
      (applyPose u r) ≤ 8 := by
    simpa only [midError,rigid_pose hu.1] using mid
  rw [← rigid_pose hu.1 p q] at big
  exact big.not_ge (equal_projections (hu.2 p hp) (hu.2 q hq) (hu.2 r hr) hm err
    (le_antisymm hh hl))

theorem crude_diameter (hb : IsConnected B) (hm : 0 < M) (pass : travels M B) :
    diameterSqLE B ((M+2)^2+50) := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  exact crude_connected hb hm ⟨g,t,en,ex,Spans.of_path path⟩

theorem bounded (hm : 0 < M) : BddAbove (physicalVolumes M) := by
  let R := Real.sqrt ((M+2)^2+50)
  have pos : 0 ≤ R := Real.sqrt_nonneg _
  refine ⟨(2*R)^3,?_⟩
  rintro v ⟨B,hc,hb,pass,rfl⟩
  obtain ⟨p,hp⟩ := hb.nonempty
  let a : P := fun i => p i - R
  let b : P := fun i => p i + R
  have ord : a ≤ b := fun i => by unfold a b; linarith
  have inc : B ⊆ Icc a b := by
    intro q hq
    have h := crude_diameter hb hm pass p hp q hq
    have each (i : Fin 3) : |q i-p i| ≤ R := by
      apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
      rw [sq_abs]
      unfold sqDist at h
      fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk] <;>
        linarith [sq_nonneg (q 0-p 0),sq_nonneg (q 1-p 1),sq_nonneg (q 2-p 2)]
    constructor <;> intro i <;> simp only [a,b] <;> linarith [(abs_le.mp (each i)).1,(abs_le.mp (each i)).2]
  have volBox : vol (Icc a b) = (2*R)^3 := by
    rw [vol,Real.volume_Icc_pi_toReal ord]
    have eq (i) : b i-a i = 2*R := by unfold a b; ring
    simp only [eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← volBox]
  exact ENNReal.toReal_mono isCompact_Icc.measure_ne_top (MeasureTheory.measure_mono inc)

theorem series_le_sSup (target : Real.sqrt 33 - 2 ≤ N) : V ≤ sSup (physicalVolumes N) := by
  have h : 0 < N := by linarith [show (2:ℝ) < Real.sqrt 33 by norm_num [Real.lt_sqrt]]
  exact series_lower target (fun _ hu => le_csSup (bounded h) hu)

/-- Input from the geometric and numerical part of REMOTE_SEPARATION.md. -/
def DiameterCut (M v : ℝ) : Prop :=
  ∀ B : Set P, IsCompact B → IsConnected B → travels M B → v ≤ vol B →
    ∃ D : ℝ, 0 ≤ D ∧ D < M ∧ D ≤ 8 ∧ diameterSqLE B (D^2)

theorem back_to_six {v : ℝ} (cut : DiameterCut M v) {u : ℝ}
    (hv : v ≤ u) (hu : u ∈ physicalVolumes M) : u ∈ physicalVolumes 6 := by
  obtain ⟨B,hc,hb,hm,rfl⟩ := hu
  obtain ⟨D,pos,gap,room,hd⟩ := cut B hc hb hm hv
  exact ⟨B,hc,hb,transfer hc hb.nonempty hd pos gap (by norm_num) (by linarith) hm,rfl⟩

theorem same_answer {v : ℝ} (target : Real.sqrt 33 - 2 ≤ M)
    (floor : v ≤ V) (cut : DiameterCut M v) :
    IsLUB (physicalVolumes M) V ∧ (V ∈ physicalVolumes M ↔ V ∈ physicalVolumes 6) := by
  have h := (distant_turns (M:=6) le_rfl).1
  refine ⟨⟨?_,fun _ u => series_lower target u⟩,
    back_to_six cut floor,fun x => volume_inclusion target x⟩
  intro u hu
  rcases le_total u v with e|e
  · exact e.trans floor
  · exact h.1 (back_to_six cut e hu)

#print axioms height_data
#print axioms span_bound
#print axioms place_cont
#print axioms place_apply
#print axioms walls
#print axioms place_legal
#print axioms place_ends
#print axioms transfer
#print axioms transfer_connected
#print axioms from_distant
#print axioms to_four
#print axioms volume_inclusion
#print axioms series_lower
#print axioms rigid_pose
#print axioms error_formula
#print axioms station_near
#print axioms material_mid
#print axioms equal_projections
#print axioms crude_connected
#print axioms crude_diameter
#print axioms bounded
#print axioms series_le_sSup
#print axioms back_to_six
#print axioms same_answer

end
end OrourkeSofa.Remote.Transfer
