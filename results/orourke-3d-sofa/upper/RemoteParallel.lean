import RemoteBallSlope
import RemoteShellError

/-!
# Transferring an entire Euclidean neighborhood

For one-sided Hausdorff error d, a similarity of ratio 1/(1+2d)
works uniformly on the whole neighborhood. In the distant problem
one can choose the original gap freely, so the estimate holds for
every d, with the same exact series as the volume bound.
-/

namespace OrourkeSofa.Remote.Parallel

open Set Metric Limit Clearance Distant BallFill ShellMetric LeftLimit
open scoped Pointwise
noncomputable section

variable {B C : Set P} {d M L w r : ℝ} {g : MatrixPose}

theorem mem {y : P} (h : 0 ≤ r) (a : sqDist 0 y ≤ r^2) : y ∈ roundBall r := by
  rw [BallFill.preimage,Set.mem_preimage,mem_closedBall,dist_zero_right]
  have b : ‖WithLp.toLp 2 y‖^2 ≤ r^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    simpa [sqDist] using a
  exact le_of_sq_le_sq b h

theorem near_sum (B : Set P) (d : ℝ) : near (B+roundBall d) B d := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hz
  refine ⟨x,hx,?_⟩
  have f : sqDist (x+y) x = sqDist 0 y := by simp [sqDist]
  rw [f]
  exact BallFill.small hy

theorem sum_connected (hb : IsConnected B) (hd : 0 ≤ d) : IsConnected (B+roundBall d) := by
  rw [BoxSum.image_sum]
  have f : Continuous (fun z : P × P => z.1+z.2) := continuous_fst.add continuous_snd
  exact (hb.prod (BallFill.connected hd)).image _ f.continuousOn

theorem safe_copy {F : P → Prop} (hr : 0 ≤ r) (he : w*d = r) (a : near C B d)
    (hg : g.1 ∈ SO) (h : ∀ x ∈ copyAt w B, safe r F (applyPose g x)) :
    ∀ z ∈ copyAt w C, F (applyPose g z) := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨q,hq,f⟩ := a p hp
  have s : sqDist 0 (w • (p-q)) = w^2*sqDist p q := by
    simp [sqDist]
    ring
  have b : w • (p-q) ∈ roundBall r := by
    apply mem hr
    rw [s,← he,mul_pow]
    exact mul_le_mul_of_nonneg_left f (sq_nonneg _)
  simpa only [smul_sub,add_sub_cancel] using
    BallFill.add hr hg (h _ (mem_image_of_mem _ hq)) b

theorem relaxed (hm : 0 < M) (hr : 0 ≤ r) (hw : 0 < w) (he : w*d = r)
    (hs : w = 1-2*r) (eq : w*L = M+2*r) (a : near C B d)
    (pass : physicalContinuum L B) : physicalContinuum M (copyAt w C) := by
  obtain ⟨g,t,en,ex,K⟩ := pass
  have mid : Spans (legal M (copyAt w C)) (extend r w g) (extend r w t) := by
    refine K.map (extend_cont r w).continuousOn ?_
    intro u hu
    refine ⟨hu.1,safe_copy hr he a hu.1 ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [extend_at,eroded_corridor_pos hm hr hw hs eq]
    exact hu.2 _ hx
  have entry (s : ℝ) := safe_copy hr he a (g:=back (extend r w g) s)
    K.left.1 (entry_room hw hs en s)
  have first : JoinedIn (legal M (copyAt w C)) (extend r w g) (back (extend r w g) 1) := by
    refine JoinedIn.ofLine (back_cont _).continuousOn (back_zero _) rfl ?_
    rintro _ ⟨s,i,rfl⟩
    refine ⟨K.left.1,fun x hx => ?_⟩
    obtain ⟨p,b,c,e,f⟩ := entry s x hx
    rcases le_total (applyPose (back (extend r w g) s) x 0) 0 with l|l
    · exact Or.inl ⟨l,b,c,e,f⟩
    exact Or.inr (Or.inl ⟨l,by linarith [i.1],b,by linarith,e,f⟩)
  refine ⟨_,_,?_,?_,(Spans.of_path first.symm).trans mid⟩
  · intro x hx
    have p := entry 1 x hx
    exact ⟨p.1.trans (by linarith),p.2⟩
  intro x hx
  have f := safe_copy hr he a (g:=slide (extend r w t) 0) K.right.1
    (exit_room hw hs eq ex 0 le_rfl) x hx
  rw [slide_zero] at f
  exact f.1

theorem ordinary (hm : 0 < M) (hr : 0 ≤ r) (hw : 0 < w) (he : w*d = r)
    (hs : w = 1-2*r) (eq : w*L = M+2*r) (a : near C B d)
    (pass : travels L B) : travels M (copyAt w C) := by
  obtain ⟨g,t,en,ex,path⟩ := insert_margin_pos hm hr hw hs eq pass
  refine ⟨g,t,safe_copy hr he a path.source_mem.1 en,
    fun x hx => (safe_copy hr he a path.target_mem.1 ex x hx).1,path.mono ?_⟩
  intro u hu
  exact ⟨hu.1,safe_copy hr he a hu.1 hu.2⟩

theorem factor (hd : 0 ≤ d) (eq : L+1 = (1+2*d)*(M+1)) :
    ∃ r : ℝ, 0 ≤ r ∧ (1+2*d)⁻¹*d = r ∧ (1+2*d)⁻¹ = 1-2*r ∧
      (1+2*d)⁻¹*L = M+2*r := by
  refine ⟨_,mul_nonneg (by positivity) hd,rfl,?_,?_⟩ <;> field_simp <;> linarith

theorem bound (hm : 0 < M) (hd : 0 ≤ d) (eq : L+1 = (1+2*d)*(M+1))
    (pass : physicalContinuum L B) (a : near C B d) (hc : IsCompact C) (hb : IsConnected C) :
    vol C ≤ (1+2*d)^3*relaxedAt M := by
  obtain ⟨r,hr,he,hs,h⟩ := factor hd eq
  have hw : 0 < (1+2*d)⁻¹ := by positivity
  have z := relaxed hm hr hw he hs h a pass
  have b := (LeftLimit.maximum hm).1.2
    (show vol (copyAt (1+2*d)⁻¹ C) ∈ relaxedVolumes M from
      ⟨_,copy_compact hc _,copy_connected hb _,z,rfl⟩)
  rw [copy_volume hc hw,inv_pow,inv_mul_le_iff₀ (by positivity)] at b
  exact b

theorem remote (hc : IsCompact B) (hb : IsConnected B) (hd : 0 ≤ d)
    (hm : Real.sqrt 33 ≤ M) (pass : physicalContinuum M B) :
    vol (B+roundBall d) ≤ (1+2*d)^3*V := by
  let L := (1+2*d)*(6+1)-1
  have target : Real.sqrt 33-2 ≤ L := by
    unfold L
    linarith [gap_length (le_refl (6:ℝ))]
  have f := ClosedTransfer.distant hm target hc hb pass
  have b := bound (M:=6) (by norm_num) hd (by unfold L; ring : L+1 = (1+2*d)*(6+1))
    f (near_sum B d) (BoxSum.sum_compact hc (BallFill.compact _)) (sum_connected hb hd)
  rwa [relaxedAt,(relaxed_maximum (M:=6) le_rfl).csSup_eq] at b

theorem ordinary_bound (hm : 0 < M) (hd : 0 ≤ d) (eq : L+1 = (1+2*d)*(M+1))
    (pass : travels L B) (a : near C B d) (hc : IsCompact C) (hb : IsConnected C) :
    vol C ≤ (1+2*d)^3*Margins.valueAt M := by
  obtain ⟨r,hr,he,hs,h⟩ := factor hd eq
  have hw : 0 < (1+2*d)⁻¹ := by positivity
  have z := ordinary hm hr hw he hs h a pass
  have b := le_csSup (Transfer.bounded hm)
    (show vol (copyAt (1+2*d)⁻¹ C) ∈ physicalVolumes M from
      ⟨_,copy_compact hc _,copy_connected hb _,z,rfl⟩)
  rw [copy_volume hc hw,inv_pow,inv_mul_le_iff₀ (by positivity)] at b
  exact b

theorem remote_of_cut (hc : IsCompact B) (hb : IsConnected B) (hd : 0 ≤ d)
    (cut : Compression.ConnectedCut M (481/250)) (high : 481/250 ≤ vol B)
    (pass : physicalContinuum M B) : vol (B+roundBall d) ≤ (1+2*d)^3*V := by
  obtain ⟨D,h,g,b,db⟩ := cut B hc hb pass high
  have p := Transfer.transfer_connected hc hb.nonempty db h g
    (by norm_num : (0:ℝ) < 6) (by linarith) pass
  exact remote hc hb hd (gap_length le_rfl).le p

theorem sub (hd : 0 ≤ d) (h : near C B d) : C ⊆ B + roundBall d := by
  intro x hx
  obtain ⟨y,hy,z⟩ := h _ hx
  refine Set.mem_add.mpr ⟨y,hy,x-y,mem hd ?_,by abel⟩
  have e : sqDist 0 (x-y) = sqDist x y := by simp [sqDist]; ring
  rwa [e]

open MeasureTheory

theorem excess (hc : IsCompact B) (hb : IsConnected B) (hd : 0 ≤ d)
    (hm : Real.sqrt 33 ≤ M) (pass : physicalContinuum M B)
    (h : near C B d) :
    vol (C \ B) ≤ (1+2*d)^3*V-vol B := by
  have u := BoxSum.sum_compact hc (BallFill.compact d)
  have i : B ⊆ B+roundBall d := sub hd (ShellError.self _ _)
  have q : vol (C \ B) ≤ vol ((B+roundBall d) \ B) :=
    measureReal_mono (sdiff_subset_sdiff (sub hd h) (Subset.refl B))
      (measure_ne_top_of_subset sdiff_subset u.measure_ne_top)
  apply q.trans
  change volume.real ((B+roundBall d) \ B) ≤ (1+2*d)^3*V-volume.real B
  rw [measureReal_sdiff i hc.measurableSet u.measure_ne_top]
  exact sub_le_sub (remote hc hb hd hm pass) le_rfl

theorem difference (hd : 0 ≤ d)
    (hm : Real.sqrt 33 ≤ M) (hl : Real.sqrt 33 ≤ L)
    (c : IsCompact B) (b : IsConnected B) (p : physicalContinuum M B)
    (u : IsCompact C) (v : IsConnected C) (q : physicalContinuum L C)
    (h : near C B d) (g : near B C d) :
    vol ((C \ B) ∪ (B \ C)) ≤
      2*((1+2*d)^3-1)*V+(V-vol B)+(V-vol C) := by
  have a : vol ((C \ B) ∪ (B \ C)) ≤ vol (C \ B) + vol (B \ C) :=
    measureReal_union_le _ _
  linarith only [a,excess c b hd hm p h,excess u v hd hl q g]

#print axioms mem
#print axioms near_sum
#print axioms sum_connected
#print axioms safe_copy
#print axioms relaxed
#print axioms ordinary
#print axioms factor
#print axioms bound
#print axioms remote
#print axioms ordinary_bound
#print axioms remote_of_cut
#print axioms sub
#print axioms excess
#print axioms difference

end
end OrourkeSofa.Remote.Parallel
