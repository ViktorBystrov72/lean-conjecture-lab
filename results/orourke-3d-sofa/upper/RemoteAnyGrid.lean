import RemotePadded

/-!
# A finite graph for the whole two-turn corridor

A rotation cell is retained when its center admits a translation
for the selected sites in a corridor with padded wall inequalities.
The two endpoint tests can use different translations. Decode into
a shorter corridor, including when both outer arms are used at once.
-/

namespace OrourkeSofa.Remote.AnyGrid

open Set Matrix Limit Distant Clearance Relation RemoteGraph Padded
noncomputable section

variable {n : ℕ} {I J : Type} (G : SolidGrid n I) (R : RotationGrid n J)
  {M L w : ℝ} {B : Set P} {S : Set I}

def fits (S : Set I) (j : J) (F : P → Prop) :=
  ∃ t : P, ∀ i ∈ S, F (applyPose (center R j,t) ((2:ℝ) • G.site i))

abbrev Nodes (S : Set I) (M : ℝ) := {j : J // fits G R S j (room M (error n))}

def accepted (M : ℝ) (S : Set I) : Prop :=
  G.linked S ∧ ∃ a b : Nodes G R S M, (1:Mat) ∈ cell R a.val ∧
    fits G R S a.val (start (error n)) ∧ fits G R S b.val (finish M (error n)) ∧
    ReflTransGen (Meets (fun j : Nodes G R S M => cell R j.val)) a b

theorem encode_cell {g : MatrixPose} {j : J} (hm : 0 < M)
    (place : g ∈ legal M (copyAt 2 B)) (h : g.1 ∈ cell R j) :
    fits G R (G.occupied B) j (room M (error n)) ∧
    (enters (copyAt 2 B) g → fits G R (G.occupied B) j (start (error n))) ∧
    (exits M (copyAt 2 B) g → fits G R (G.occupied B) j (finish M (error n))) := by
  refine ⟨⟨g.2,?_⟩,fun en => ⟨g.2,?_⟩,fun ex => ⟨g.2,?_⟩⟩
  · rintro i ⟨p,hp,hi⟩
    have a := (Padded.initial hm _).1 (place.2 _ (mem_image_of_mem (fun x : P => (2:ℝ) • x) hp))
    simpa only [zero_add] using (perturb (rounding G R hi h g.2) M 0).1 a
  · rintro i ⟨p,hp,hi⟩
    have a := (Padded.initial hm _).2.1 (en _ (mem_image_of_mem (fun x : P => (2:ℝ) • x) hp))
    simpa only [zero_add] using (perturb (rounding G R hi h g.2) M 0).2.1 a
  · rintro i ⟨p,hp,hi⟩
    have a := (Padded.initial hm _).2.2 (ex _ (mem_image_of_mem (fun x : P => (2:ℝ) • x) hp))
    simpa only [zero_add] using (perturb (rounding G R hi h g.2) M 0).2.2 a

theorem encode [Finite I] [Finite J] (hm : 0 < M) (sub : B ⊆ box)
    (hb : IsConnected B) (pass : UniversalBox.fixed M (copyAt 2 B)) :
    accepted G R M (G.occupied B) := by
  obtain ⟨g,t,e,en,ex,path⟩ := pass
  obtain ⟨a,ha⟩ := cell_cover R path.left.1
  obtain ⟨b,hb'⟩ := cell_cover R path.right.1
  obtain ⟨f,l,_⟩ := encode_cell G R hm path.left ha
  obtain ⟨d,_,u⟩ := encode_cell G R hm path.right hb'
  obtain ⟨K,_,conn,i,hg,ht⟩ := path
  refine ⟨G.occupied_linked sub hb,⟨a,f⟩,⟨b,d⟩,e ▸ ha,l en,u ex,?_⟩
  refine walk_of_cover (fun j : Nodes G R (G.occupied B) M => cell R j.val) (fun j => cell_closed R j.val)
    (conn.isPreconnected.image Prod.fst continuous_fst.continuousOn) ?_
    ⟨_,mem_image_of_mem _ hg,ha⟩ ⟨_,mem_image_of_mem _ ht,hb'⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨j,hj⟩ := cell_cover R (i hv).1
  exact ⟨⟨j,(encode_cell G R hm (i hv) hj).1⟩,hj⟩

def solid (S : Set I) (w : ℝ) := copyAt w (copyAt 2 (G.raw S))

def offset (n : ℕ) (w : ℝ) (t : P) := shift (w*(error n+error n)) w t

theorem position (A : Mat) (t p : P) (w : ℝ) :
    applyPose (A,offset n w t) (w • ((2:ℝ) • p)) =
      shift (w*(error n+error n)) w (applyPose (A,t) ((2:ℝ) • p)) :=
  extend_at _ w (A,t) _

theorem decode_cell (hw : 0 < w) (hl : 0 < L) (e : w*Padded.width n = 1)
    (hM : w*(M+1) = L+1) {j : J}
    (fit : fits G R S j (room M (error n))) :
    ∃ t : P, ∀ A ∈ cell R j, (A,t) ∈ legal L (solid G S w) := by
  obtain ⟨t,h⟩ := fit
  refine ⟨offset n w t,?_⟩
  intro C hc
  refine ⟨cell_so R hc,?_⟩
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  rw [position]
  exact (rescale hw hl e hM _).1
    ((perturb (rounding G R hi hc t).symm M (error n)).1 (h i i.property))

theorem decode_start (hw : 0 < w) (hl : 0 < L) (e : w*Padded.width n = 1)
    (hM : w*(M+1) = L+1) {A : Mat} {j : J} (hA : A ∈ cell R j)
    (fit : fits G R S j (start (error n))) :
    ∃ t : P, enters (solid G S w) (A,t) ∧ (A,t) ∈ legal L (solid G S w) := by
  obtain ⟨t,h⟩ := fit
  let b := offset n w t - ![1,0,0]
  have en : enters (solid G S w) (A,b) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have r := (rescale hw hl e hM _).2.1
      ((perturb (rounding G R hi hA t).symm M (error n)).2.1 (h i i.property))
    rw [← position] at r
    simpa only [applyPose,add_sub_assoc,b] using r
  exact ⟨b,en,cell_so R hA,fun p hp => Or.inl (en p hp)⟩

theorem decode_finish (hw : 0 < w) (hl : 0 < L) (e : w*Padded.width n = 1)
    (hM : w*(M+1) = L+1) {A : Mat} {j : J} (hA : A ∈ cell R j)
    (fit : fits G R S j (finish M (error n))) :
    ∃ t : P, exits L (solid G S w) (A,t) ∧ (A,t) ∈ legal L (solid G S w) := by
  obtain ⟨t,h⟩ := fit
  have ex : exits L (solid G S w) (A,offset n w t) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    rw [position]
    exact (rescale hw hl e hM _).2.2
      ((perturb (rounding G R hi hA t).symm M (error n)).2.2 (h i i.property))
  exact ⟨_,ex,cell_so R hA,fun p hp => Or.inr (Or.inr (ex p hp))⟩

theorem decode [Finite I] (hw : 0 < w) (hl : 0 < L) (e : w*Padded.width n = 1)
    (hM : w*(M+1) = L+1) (h : accepted G R M S) : travels L (solid G S w) := by
  obtain ⟨linked,a,b,ha,first,last,walk⟩ := h
  have hc : IsCompact (solid G S w) := copy_compact (copy_compact (G.raw_compact S) _) _
  have hb : IsConnected (solid G S w) :=
    copy_connected (copy_connected (G.raw_path linked).isConnected _) _
  have f (j : Nodes G R S M) :=
    decode_cell G R hw hl e hM j.property
  choose t ok using f
  obtain ⟨u,en,hu⟩ := decode_start G R hw hl e hM ha first
  obtain ⟨v,ex,hv⟩ := decode_finish G R hw hl e hM (cell_center R b.val) last
  have path := passage_of_walk (fun j : Nodes G R S M => cell R j.val)
    (legal L (solid G S w)) (fun j A => (A,t j)) (fun _ => cell_path R _)
    (fun _ => (continuous_id.prodMk continuous_const).continuousOn)
    (fun j _ ⟨A,hA,eq⟩ => eq ▸ ok j A hA)
    (fun i j A hi hj => PoseLift.same hl hc hb.nonempty A _ _ (ok i A hi) (ok j A hj))
    walk ha (cell_center R b.val)
  exact ⟨_,_,en,ex,(PoseLift.same hl hc hb.nonempty _ _ _ hu path.source_mem).trans
    (path.trans (PoseLift.same hl hc hb.nonempty _ _ _ path.target_mem hv))⟩

#print axioms encode_cell
#print axioms encode
#print axioms position
#print axioms decode_cell
#print axioms decode_start
#print axioms decode_finish
#print axioms decode

end
end OrourkeSofa.Remote.AnyGrid
