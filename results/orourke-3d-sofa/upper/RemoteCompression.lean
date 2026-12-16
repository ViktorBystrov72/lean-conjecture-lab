import RemoteTransfer
import RemoteSeparation

/-!
# Comparing physical passages in shorter corridors

A point at the mean entrance station has to visit the first corner.
The squared distances to that point at entry still bound both ends
there. This gives a short diameter proof without fixing any rotations.
-/

namespace OrourkeSofa.Remote.Compression

open Set Matrix Translation Transfer Distant Limit
noncomputable section

variable {B : Set P} {M N : ℝ} {p q r : P}

theorem intermediate_chord (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B)
    (big : 33 < sqDist p q) {u : ℝ} (hu : 33 < u) :
    ∃ w ∈ B, 33 < sqDist p w ∧ sqDist p w ≤ u := by
  rcases le_total (sqDist p q) u with h|h
  · exact ⟨q,hq,big,h⟩
  have c : Continuous (sqDist p) := by unfold sqDist; fun_prop
  have he : u ∈ sqDist p '' B :=
    (hb.isPreconnected.image _ c.continuousOn).ordConnected.out
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      ⟨by simp only [sqDist,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          zero_pow,add_zero]; linarith,h⟩
  obtain ⟨w,hw,rfl⟩ := he
  exact ⟨w,hw,hu,le_rfl⟩

theorem relax (pass : travels M B) : physicalContinuum M B := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  exact ⟨g,t,en,ex,Spans.of_path path⟩

theorem visit_corner (hm : 0 < M) (pass : physicalContinuum M B) (hr : r ∈ B) :
    ∃ g ∈ legal M B, 0 ≤ applyPose g r 0 ∧ applyPose g r 1 ≤ 1 := by
  obtain ⟨g,t,en,ex,K,_,hc,sub,a,b⟩ := pass
  have c (i : Fin 3) : Continuous (fun u => applyPose u r i) :=
    (continuous_apply i).comp
      (Opposition.action_cont.comp (continuous_id.prodMk (continuous_const (y:=r))))
  obtain ⟨u,hu,hx,hy⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
    (isClosed_le continuous_const (c 0)) (isClosed_le (c 1) continuous_const)
    (fun _ h => ((walls hm _).mp ((sub h).2 r hr)).2.2.2.2.1)
    ⟨t,b,(ex r hr).1⟩ ⟨g,a,(en r hr).2.2.1⟩
  exact ⟨u,sub hu,hx,hy⟩

open Separation

def weighted (p q r : P) (l k H : ℝ) : Prop :=
  sqDist p q+(1/k-l)+(1/l-k)-(l*k-1)*H/den l k ≤
    (1+1/l)*sqDist p r+(1+1/k)*sqDist q r

/-- At a visit of r to the first corner, each end satisfies a
different unit bound, or one of the cross terms is nonnegative.
No choice of the direction of the chord is necessary. -/
theorem corner_weighted (hm : 0 < M) (hp : corridor M p) (hq : corridor M q)
    (hr : corridor M r) (rx : 0 ≤ r 0) (ry : r 1 ≤ 1)
    {l k H : ℝ} (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k)
    (slab : (q 2-p 2)^2 ≤ H) : weighted p q r l k H := by
  obtain ⟨px,py,_,_,u,_⟩ := (walls hm _).mp hp
  obtain ⟨qx,qy,_,_,v,_⟩ := (walls hm _).mp hq
  obtain ⟨rx',ry',_⟩ := (walls hm _).mp hr
  have z : ((r 2-p 2)-(r 2-q 2))^2 ≤ H := by
    rwa [show (r 2-p 2)-(r 2-q 2) = q 2-p 2 by ring]
  have unit {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
      (a-b)^2 ≤ 1 := by
    have e : |a-b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    simpa using sq_coord e
  by_cases swap : 0 ≤ p 0 ∧ q 1 ≤ 1
  · exact weighted_distances hl hk prod (Or.inl (unit rx rx' swap.1 px))
      (Or.inl (unit ry' ry qy swap.2)) z
      (show sqDist p r = (r 1-p 1)^2+(r 0-p 0)^2+(r 2-p 2)^2 by unfold sqDist; ring)
      (show sqDist q r = (r 1-q 1)^2+(r 0-q 0)^2+(r 2-q 2)^2 by unfold sqDist; ring)
      (show sqDist p q = ((r 1-p 1)-(r 1-q 1))^2+((r 0-p 0)-(r 0-q 0))^2+
        ((r 2-p 2)-(r 2-q 2))^2 by unfold sqDist; ring)
  have left : (r 1-p 1)^2 ≤ 1 ∨ 0 ≤ (r 1-q 1)*(r 1-p 1) := by
    by_cases h : p 1 ≤ 1
    · exact Or.inl (unit ry' ry py h)
    have e : ¬q 1 ≤ 1 := fun h' => swap ⟨u.resolve_right h,h'⟩
    exact Or.inr (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  have right : (r 0-q 0)^2 ≤ 1 ∨ 0 ≤ (r 0-p 0)*(r 0-q 0) := by
    by_cases h : 0 ≤ q 0
    · exact Or.inl (unit rx rx' h qx)
    have e : ¬0 ≤ p 0 := fun h' => swap ⟨h',v.resolve_left h⟩
    exact Or.inr (mul_nonneg (by linarith) (by linarith))
  exact weighted_distances hl hk prod left right z
    (show sqDist p r = (r 0-p 0)^2+(r 1-p 1)^2+(r 2-p 2)^2 from rfl)
    (show sqDist q r = (r 0-q 0)^2+(r 1-q 1)^2+(r 2-q 2)^2 from rfl)
    (show sqDist p q = ((r 0-p 0)-(r 0-q 0))^2+((r 1-p 1)-(r 1-q 1))^2+
      ((r 2-p 2)-(r 2-q 2))^2 by unfold sqDist; ring)

theorem slab_of_near (hm : 0 < M) (hp : corridor M p) (ry : r 1 ≤ 1)
    (cut : sqDist p r < M^2) : p 2 ∈ Icc (0:ℝ) 1 := by
  have b : (r 1-p 1)^2 ≤ sqDist p r := by
    unfold sqDist
    linarith only [sq_nonneg (r 0-p 0),sq_nonneg (r 2-p 2)]
  obtain ⟨_,_,_,lo,_,hi⟩ := (walls hm _).mp hp
  refine ⟨lo,hi.resolve_left ?_⟩
  intro high
  have e : M^2 ≤ (p 1-r 1)^2 := by gcongr; linarith
  linarith only [e,b,cut]

theorem physical_test (hm : 0 < M) (pass : physicalContinuum M B)
    (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B)
    {H : ℝ} (slab : ∀ g ∈ legal M B, applyPose g r 1 ≤ 1 →
      (applyPose g q 2-applyPose g p 2)^2 ≤ H)
    {l k : ℝ} (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k) : weighted p q r l k H := by
  obtain ⟨g,hg,rx,ry⟩ := visit_corner hm pass hr
  simpa only [weighted,rigid_pose hg.1] using
    (corner_weighted hm (hg.2 p hp) (hg.2 q hq) (hg.2 r hr) rx ry hl hk prod (slab g hg ry))

theorem local_test (hm : 0 < M) (pass : physicalContinuum M B)
    (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B) (a : sqDist p r < M^2) (b : sqDist q r < M^2)
    {l k : ℝ} (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k) : weighted p q r l k 1 := by
  apply physical_test hm pass hp hq hr _ hl hk prod
  intro g hg ry
  obtain ⟨u,v⟩ := slab_of_near hm (hg.2 p hp) ry (by rwa [rigid_pose hg.1])
  obtain ⟨w,x⟩ := slab_of_near hm (hg.2 q hq) ry (by rwa [rigid_pose hg.1])
  have e : |applyPose g q 2-applyPose g p 2| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  simpa using sq_coord e

def onChord (p q : P) (t : ℝ) : P := fun i => (1-t)*p i+t*q i

theorem ball_bound {l k H : ℝ} (hl : 0 < l) (hk : 0 < k) (test : weighted p q r l k H) :
    radiusSq l k (sqDist p q) H ≤ sqDist (onChord p q (Separation.weight l k)) r := by
  have eq (t : ℝ) : sqDist (onChord p q t) r =
      (1-t)*sqDist p r+t*sqDist q r-t*(1-t)*sqDist p q := by
    unfold onChord sqDist
    ring
  rw [eq]
  exact Separation.ball hl hk test

/-- A local chord obstruction for either model of passage, at any
positive gap. Only the two distances to the tested point are needed. -/
theorem excluded_ball (hm : 0 < M) (pass : physicalContinuum M B)
    (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B) (a : sqDist p r < M^2) (b : sqDist q r < M^2)
    {l k : ℝ} (hl : 0 < l) (hk : 0 < k) (prod : 1 < l*k) :
    radiusSq l k (sqDist p q) 1 ≤ sqDist (onChord p q (Separation.weight l k)) r :=
  ball_bound hl hk (local_test hm pass hp hq hr a b hl hk prod)

theorem connected_diameter (hb : IsConnected B) (hm : 0 < M) (room : 41 < 4*M^2)
    (pass : physicalContinuum M B) : diameterSqLE B 33 := by
  intro p hp q hq
  by_contra! big
  have hu : 33 < (4*M^2+25)/2 := by linarith
  obtain ⟨w,hw,large,small⟩ := intermediate_chord hb hp hq big hu
  have near : sqDist p w/4+2 < M^2 := by linarith only [room,small]
  obtain ⟨g,t,en,ex,path⟩ := pass
  obtain ⟨r,hr,mid,left,right⟩ := material_mid hb path.left.1 en hp hw
  have test := local_test (l:=3) (k:=3) hm ⟨g,t,en,ex,path⟩ hp hw hr (left.trans_lt near)
    (right.trans_lt near) (by norm_num) (by norm_num) (by norm_num)
  unfold weighted den at test
  unfold midError at mid
  linarith only [test,mid,large]

theorem diameter (hb : IsConnected B) (hm : 0 < M) (room : 41 < 4*M^2)
    (pass : travels M B) : diameterSqLE B 33 :=
  connected_diameter hb hm room (relax pass)

def fullSlab (B : Set P) (g : MatrixPose) := ∀ p ∈ B, applyPose g p 2 ≤ 1

/-- The relevant endpoint and negative diagonal tests are scalar
geometric inputs. A connected set of legal poses suffices to force
the positive diagonal in the full slab, even with backtracking. -/
theorem diagonal_event (hc : IsCompact B) (hb : B.Nonempty) (hm : 0 < M)
    {g t : MatrixPose} (en : enters B g) (ex : exits M B t)
    (pass : Spans (legal M B) g t) {x y : MatrixPose → ℝ}
    (cx : Continuous x) (cy : Continuous y) (start : |y g| ≤ x g)
    (high : ∀ v ∈ legal M B, fullSlab B v → hi B v = M+1 → x v < |y v|)
    (neg : ∀ v ∈ legal M B, fullSlab B v → x v+y v ≠ 0) :
    ∃ v ∈ legal M B, fullSlab B v ∧ hi B v < M+1 ∧ 0 < x v ∧ x v = y v := by
  obtain ⟨K,_,conn,sub,a,b⟩ := pass
  let f (v : MatrixPose) := max (hi B v-(M+1)) (|y v|-x v)
  have ch : Continuous (hi B) := hc.continuous_sSup (f:=fun g p => applyPose g p 1)
    ((continuous_apply 1).comp Opposition.action_cont)
  have cf : Continuous f := (ch.sub continuous_const).max (cy.abs.sub cx)
  have cl : IsClosed {v | fullSlab B v} := by
    simp only [fullSlab,ofPred_forall]
    refine isClosed_iInter (fun p => isClosed_iInter (fun _ => ?_))
    exact isClosed_le ((continuous_apply 2).comp
      (Opposition.action_cont.comp (continuous_id.prodMk (continuous_const (y:=p)))))
      continuous_const
  obtain ⟨_,⟨p,hp,hp'⟩,_⟩ := height_data hc hb g
  have entry : f g ≤ 0 := max_le (by linarith [(en p hp).2.2.1]) (sub_nonpos.mpr start)
  obtain ⟨q,hq⟩ := hb
  have exit : 0 ≤ f t := le_max_of_le_left (sub_nonneg.mpr
    ((ex q hq).2.2.1.trans ((height_data hc ⟨q,hq⟩ t).2.2 q hq).2))
  obtain ⟨v,hv,⟨sl,le⟩,ge⟩ := isPreconnected_closed_iff.mp conn.isPreconnected _ _
    (cl.inter (isClosed_le cf continuous_const)) (isClosed_le continuous_const cf)
    (by
      intro v hv
      by_cases h : 0 ≤ f v
      · exact Or.inr h
      left
      refine ⟨?_,(lt_of_not_ge h).le⟩
      intro r hr
      refine ((walls hm _).mp ((sub hv).2 r hr)).2.2.2.2.2.resolve_left ?_
      intro top
      exact h (le_max_of_le_left (sub_nonneg.mpr
        (top.trans ((height_data hc ⟨q,hq⟩ v).2.2 r hr).2))))
    ⟨g,a,⟨fun r hr => (en r hr).2.2.2.2,entry⟩⟩ ⟨t,b,exit⟩
  change f v ≤ 0 at le
  change 0 ≤ f v at ge
  obtain ⟨top,major⟩ := max_le_iff.mp le
  have below : hi B v < M+1 := by
    apply lt_of_le_of_ne (sub_nonpos.mp top)
    exact fun e => (high v (sub hv) sl e).not_ge (sub_nonpos.mp major)
  have e : x v = |y v| := le_antisymm
    (sub_nonneg.mp ((le_max_iff.mp ge).resolve_left (by linarith))) (sub_nonpos.mp major)
  have pos : 0 < y v := by
    by_contra! hn
    rw [abs_of_nonpos hn] at e
    exact neg v (sub hv) sl (by linarith)
  rw [abs_of_pos pos] at e
  exact ⟨v,sub hv,sl,below,by linarith,e⟩

def dropBy (B : Set P) (N : ℝ) (g : MatrixPose) := max 0 (hi B g-(N+2))

def shift (B : Set P) (N : ℝ) (g : MatrixPose) : MatrixPose :=
  (g.1, g.2 - ![0,dropBy B N g,0])

theorem shift_cont (hc : IsCompact B) (N : ℝ) : Continuous (shift B N) := by
  have h : Continuous (hi B) := hc.continuous_sSup (f:=fun g p => applyPose g p 1)
    ((continuous_apply 1).comp Opposition.action_cont)
  have d : Continuous (dropBy B N) := continuous_const.max (h.sub continuous_const)
  refine continuous_fst.prodMk (continuous_snd.sub (continuous_pi ?_))
  intro i
  fin_cases i
  · exact continuous_const
  · exact d
  · exact continuous_const

theorem shift_apply (B : Set P) (N : ℝ) (g : MatrixPose) (p : P) :
    applyPose (shift B N g) p =
      applyPose g p - ![0,dropBy B N g,0] := by
  simp only [applyPose,shift,sub_eq_add_neg,add_assoc]

theorem drop_bound (hc : IsCompact B) (hb : B.Nonempty) (pos : 0 < N) (sm : N ≤ M)
    {g : MatrixPose} (hg : g ∈ legal M B) : dropBy B N g ≤ M-N := by
  obtain ⟨_,⟨q,hq,eq⟩,_⟩ := height_data hc hb g
  have top : hi B g ≤ M+2 := eq ▸ ((walls (pos.trans_le sm) _).mp (hg.2 q hq)).2.2.1
  exact max_le (by linarith) (by linarith)

theorem shift_legal (hc : IsCompact B) (hb : B.Nonempty) (pos : 0 < N) (sm : N ≤ M)
    {g : MatrixPose} (hg : g ∈ legal M B) (span : hi B g-lo B g ≤ N+2) :
    shift B N g ∈ legal N B := by
  refine ⟨hg.1,?_⟩
  intro p hp
  obtain ⟨x,y,_,z,u,v⟩ := (walls (pos.trans_le sm) _).mp (hg.2 p hp)
  obtain ⟨low,high⟩ := (height_data hc hb g).2.2 p hp
  have down := drop_bound hc hb pos sm hg
  have nonneg : 0 ≤ dropBy B N g := le_max_left _ _
  have height : hi B g-(N+2) ≤ dropBy B N g := le_max_right _ _
  have room : dropBy B N g ≤ applyPose g p 1 := max_le y (by linarith)
  apply (walls pos _).mpr
  rw [shift_apply]
  change Fits N (applyPose g p 0-0) (applyPose g p 1-dropBy B N g) (applyPose g p 2-0)
  rw [sub_zero,sub_zero]
  exact ⟨x,by linarith,by linarith,z,u.imp_right (by intro; linarith),
    v.imp_left (by intro; linarith)⟩

/-- No assumption about a gap between successive turns on the source path. -/
theorem shift_ends (hc : IsCompact B) (hb : B.Nonempty) (pos : 0 < N) (sm : N ≤ M)
    (room : ∀ g ∈ legal M B, hi B g-lo B g ≤ N+2)
    {g t : MatrixPose} (ht : t ∈ legal M B) (en : enters B g) (ex : exits M B t) :
    enters B (shift B N g) ∧ exits N B (shift B N t) := by
  constructor
  · obtain ⟨_,⟨q,hq,eq⟩,_⟩ := height_data hc hb g
    have top : hi B g ≤ 1 := eq ▸ (en q hq).2.2.1
    have zero : dropBy B N g = 0 := max_eq_left (by linarith)
    intro p hp
    rw [shift_apply,zero]
    change applyPose g p 0-0 ≤ 0 ∧ 0 ≤ applyPose g p 1-0 ∧ applyPose g p 1-0 ≤ 1 ∧
      0 ≤ applyPose g p 2-0 ∧ applyPose g p 2-0 ≤ 1
    simpa only [inlet,sub_zero] using en p hp
  · intro p hp
    obtain ⟨x,x',y,_,z⟩ := ex p hp
    have h := (walls pos _).mp ((shift_legal hc hb pos sm ht (room t ht)).2 p hp)
    refine ⟨?_,h.1,?_,h.2.2.1,h.2.2.2.1⟩
    · rw [shift_apply]
      exact x.trans (sub_zero (applyPose t p 0)).ge
    · rw [shift_apply]
      change N+1 ≤ applyPose t p 1-dropBy B N t
      linarith only [drop_bound hc hb pos sm ht,y]

theorem compress (hc : IsCompact B) (hb : B.Nonempty) (pos : 0 < N) (sm : N ≤ M)
    (room : ∀ g ∈ legal M B, hi B g-lo B g ≤ N+2)
    (pass : travels M B) : travels N B := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  have ends := shift_ends hc hb pos sm room (Spans.of_path path).right en ex
  refine ⟨_,_,ends.1,ends.2,(path.map (shift_cont hc N).continuousOn).mono ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact shift_legal hc hb pos sm hw (room w hw)

theorem compress_connected (hc : IsCompact B) (hb : B.Nonempty) (pos : 0 < N) (sm : N ≤ M)
    (room : ∀ g ∈ legal M B, hi B g-lo B g ≤ N+2)
    (pass : physicalContinuum M B) : physicalContinuum N B := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  have ends := shift_ends hc hb pos sm room path.right en ex
  exact ⟨_,_,ends.1,ends.2,path.map (shift_cont hc N).continuousOn
    (fun w h => shift_legal hc hb pos sm h (room w h))⟩

theorem room_of_target (target : Real.sqrt 33-2 ≤ N) (sm : N ≤ M) :
    0 < N ∧ 41 < 4*M^2 := by
  have h : (11:ℝ)/2 < Real.sqrt 33 := by norm_num [Real.lt_sqrt]
  have l : 7/2 < M := by linarith
  exact ⟨by linarith,by nlinarith⟩

theorem shorter (hc : IsCompact B) (hb : IsConnected B) (target : Real.sqrt 33-2 ≤ N)
    (sm : N ≤ M) (pass : travels M B) : travels N B := by
  obtain ⟨pos,room⟩ := room_of_target target sm
  have hd : diameterSqLE B (Real.sqrt 33 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
    exact diameter hb (pos.trans_le sm) room pass
  exact compress hc hb.nonempty pos sm (fun _ hg =>
    (span_bound hc hb.nonempty hd (Real.sqrt_nonneg _) hg.1).trans (by linarith)) pass

theorem smaller_gap (target : Real.sqrt 33-2 ≤ N) (sm : N ≤ M) :
    physicalVolumes M ⊆ physicalVolumes N := by
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,shorter hc hb target sm pass,rfl⟩

theorem shorter_connected (hc : IsCompact B) (hb : IsConnected B) (target : Real.sqrt 33-2 ≤ N)
    (sm : N ≤ M) (pass : physicalContinuum M B) : physicalContinuum N B := by
  obtain ⟨pos,room⟩ := room_of_target target sm
  have hd : diameterSqLE B (Real.sqrt 33 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
    exact connected_diameter hb (pos.trans_le sm) room pass
  exact compress_connected hc hb.nonempty pos sm (fun _ hg =>
    (span_bound hc hb.nonempty hd (Real.sqrt_nonneg _) hg.1).trans (by linarith)) pass

theorem smaller_gap_connected (target : Real.sqrt 33-2 ≤ N) (sm : N ≤ M) :
    relaxedVolumes M ⊆ relaxedVolumes N := by
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,shorter_connected hc hb target sm pass,rfl⟩

theorem antitone : AntitoneOn (fun M => sSup (physicalVolumes M)) (Ici (Real.sqrt 33-2)) := by
  intro N hN M hM sm
  have ne : (physicalVolumes M).Nonempty := by
    obtain ⟨B,h,_⟩ := physical_sequence
    obtain ⟨hc,hb,_,pass⟩ := h 0
    exact ⟨_,volume_inclusion hM ⟨B 0,hc,hb,(pass 6 le_rfl).weaken,rfl⟩⟩
  exact csSup_le ne (fun _ hu => le_csSup (bounded (room_of_target hN sm).1)
    (smaller_gap hN sm hu))

/-- An unconditional range for the series, with no input from a
numerical volume estimate or a computer-assisted exclusion. -/
theorem distant_class (m : Real.sqrt 33 < M) (n : Real.sqrt 33-2 ≤ N)
    (hc : IsCompact B) (hb : IsConnected B) (pass : travels M B) : travels N B := by
  have pos := (room_of_target n le_rfl).1
  have h : diameterSqLE B (Real.sqrt 33 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
    obtain ⟨a,b⟩ := room_of_target (N:=M) (by linarith) le_rfl
    exact diameter hb a b pass
  exact Transfer.transfer hc hb.nonempty h (Real.sqrt_nonneg _) m pos (by linarith) pass

theorem distant_connected (m : Real.sqrt 33 < M) (n : Real.sqrt 33-2 ≤ N)
    (hc : IsCompact B) (hb : IsConnected B) (pass : physicalContinuum M B) : physicalContinuum N B := by
  have pos := (room_of_target n le_rfl).1
  have h : diameterSqLE B (Real.sqrt 33 ^ 2) := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 33)]
    obtain ⟨a,b⟩ := room_of_target (N:=M) (by linarith) le_rfl
    exact connected_diameter hb a b pass
  exact transfer_connected hc hb.nonempty h (Real.sqrt_nonneg _) m pos (by linarith) pass

theorem connected_inclusion (target : Real.sqrt 33-2 ≤ N) :
    relaxedVolumes 6 ⊆ relaxedVolumes N := by
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,distant_connected (gap_length le_rfl) target hc hb pass,rfl⟩

theorem connected_series (m : Real.sqrt 33 < M) :
    relaxedVolumes M = Icc 0 V := by
  rw [show Icc 0 V = relaxedVolumes 6 from (relaxed_interval le_rfl).symm]
  refine Subset.antisymm ?_ (connected_inclusion (by linarith))
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,distant_connected m (by linarith [gap_length (le_refl (6:ℝ))]) hc hb pass,rfl⟩

theorem equal_class (m : Real.sqrt 33 < M) :
    physicalVolumes M = physicalVolumes 6 := by
  refine Subset.antisymm ?_ (volume_inclusion (by linarith))
  rintro v ⟨B,hc,hb,pass,rfl⟩
  exact ⟨B,hc,hb,distant_class m (by linarith [gap_length (le_refl (6:ℝ))]) hc hb pass,rfl⟩

theorem series (m : Real.sqrt 33 < M) :
    IsLUB (physicalVolumes M) V ∧ (V ∈ physicalVolumes M ↔ V ∈ physicalVolumes 6) := by
  rw [equal_class m]
  exact ⟨(distant_turns le_rfl).1,Iff.rfl⟩

/-- The geometric input for the stronger threshold. -/
def ConnectedCut (M v : ℝ) : Prop :=
  ∀ B : Set P, IsCompact B → IsConnected B → physicalContinuum M B → v ≤ vol B →
    ∃ D : ℝ, 0 ≤ D ∧ D < M ∧ D ≤ 8 ∧ diameterSqLE B (D^2)

theorem all_volumes {v : ℝ} (target : Real.sqrt 33-2 ≤ M) (floor : v ≤ V)
    (cut : ConnectedCut M v) :
    physicalVolumes M = physicalVolumes 6 ∧ relaxedVolumes M = Icc 0 V := by
  have ordinary : DiameterCut M v := fun A c k p h => cut A c k (relax p) h
  constructor
  · refine Subset.antisymm ?_ (volume_inclusion target)
    intro u hu
    rcases lt_or_ge u v with low|high
    · obtain ⟨B,_,_,_,rfl⟩ := hu
      exact (volume_interval le_rfl).1 ⟨ENNReal.toReal_nonneg,low.trans_le floor⟩
    · exact back_to_six ordinary high hu
  · refine Subset.antisymm ?_ ?_
    · rintro u ⟨B,hc,hb,pass,rfl⟩
      refine ⟨ENNReal.toReal_nonneg,?_⟩
      rcases le_total (vol B) v with low|high
      · exact low.trans floor
      obtain ⟨D,h,g,b,hd⟩ := cut B hc hb pass high
      have x : vol B ∈ relaxedVolumes 6 :=
        ⟨B,hc,hb,transfer_connected hc hb.nonempty hd h g (by norm_num) (by linarith) pass,rfl⟩
      exact (relaxed_maximum le_rfl).2 x
    · rw [show Icc 0 V = relaxedVolumes 6 from (relaxed_interval le_rfl).symm]
      exact connected_inclusion target

#print axioms intermediate_chord
#print axioms relax
#print axioms visit_corner
#print axioms corner_weighted
#print axioms slab_of_near
#print axioms physical_test
#print axioms local_test
#print axioms ball_bound
#print axioms excluded_ball
#print axioms connected_diameter
#print axioms diameter
#print axioms diagonal_event
#print axioms shift_cont
#print axioms shift_apply
#print axioms drop_bound
#print axioms shift_legal
#print axioms shift_ends
#print axioms compress
#print axioms compress_connected
#print axioms room_of_target
#print axioms shorter
#print axioms smaller_gap
#print axioms shorter_connected
#print axioms smaller_gap_connected
#print axioms antitone
#print axioms distant_class
#print axioms distant_connected
#print axioms connected_inclusion
#print axioms connected_series
#print axioms equal_class
#print axioms series
#print axioms all_volumes

end
end OrourkeSofa.Remote.Compression
