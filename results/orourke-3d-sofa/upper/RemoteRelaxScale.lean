import RemoteInterior
import RemoteRightLimit

/-!
# From a relaxed passage to an ordinary passage at every shorter length

An affine change of scale inserts a uniform margin. Compactness turns
this into interior feasibility of each orientation of the given trace,
so the fixed-row lifts give a continuous passage.
-/

namespace OrourkeSofa.Remote.RelaxScale

open Set Filter Topology Limit Clearance PoseLift Interior Distant
noncomputable section

variable {M L r w : ℝ} {B : Set P} {g : MatrixPose}

theorem inside_of_open (hc : IsCompact B) (hg : g.1 ∈ SO)
    (h : ∀ p ∈ B, applyPose g p ∈ interior {q | corridor M q}) :
    g.1 ∈ Interior.inside (feasible M B) := by
  let f := fun t : Mat × P => applyPose (t.1,g.2) t.2
  have c : Continuous f :=
    Opposition.action_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have hit : {g.1} ×ˢ B ⊆ f ⁻¹' interior {q | corridor M q} := by
    rintro ⟨R,p⟩ ⟨i,hp⟩
    change R = g.1 at i
    subst R
    exact h p hp
  obtain ⟨U,V,u,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton hc
    (isOpen_interior.preimage c) hit
  refine ⟨hg,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (u.mem_nhds (i (mem_singleton _))),
    self_mem_nhdsWithin] with R hr hR
  exact ⟨g.2,hR,fun p hp => interior_subset (k (show (R,p) ∈ U ×ˢ V from ⟨hr,j hp⟩))⟩

theorem inside_copy (hm : 0 < M) (hr : 0 < r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (hc : IsCompact B) (hg : g ∈ legal L B) :
    g.1 ∈ Interior.inside (feasible M (copyAt w B)) := by
  apply inside_of_open (g:=extend r w g) (copy_compact hc _) hg.1
  rintro _ ⟨p,hp,rfl⟩
  apply in_open hr
  rw [extend_at,eroded_corridor_pos hm hr.le hw hs he]
  exact hg.2 p hp

theorem passage (hm : 0 < M) (hr : 0 < r) (hw : 0 < w)
    (hs : w = 1-2*r) (he : w*L = M+2*r) (hc : IsCompact B) (hb : IsConnected B)
    (pass : physicalContinuum L B) : travels M (copyAt w B) := by
  obtain ⟨g,t,en,ex,K,_,hk,sub,a,b⟩ := pass
  refine crossing hm (copy_compact hc _) (copy_connected hb _).nonempty
    (hk.2.image Prod.fst continuous_fst.continuousOn) ?_
    (g:=back (extend r w g) 1) (t:=slide (extend r w t) 1)
    ⟨g,a,rfl⟩ ⟨t,b,rfl⟩ ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact inside_copy hm hr hw hs he hc (sub hz)
  · intro p hp
    have i := at_center hr.le (entry_room hw hs en 1 p hp)
    exact ⟨i.1.trans (by linarith),i.2⟩
  · exact fun p hp => (at_center hr.le (exit_room hw hs he ex 1 zero_le_one p hp)).1

theorem scaled (hm : 0 < M) (h : M < L) (hc : IsCompact B) (hb : IsConnected B)
    (pass : physicalContinuum L B) : travels M (copyAt ((M+1)/(L+1)) B) := by
  let w := (M+1)/(L+1)
  have hw : 0 < w := div_pos (by linarith) (by linarith)
  have hl : w < 1 := (div_lt_one (by linarith : 0 < L+1)).mpr (by linarith)
  have e : w*(L+1) = M+1 := div_mul_cancel₀ _ (by linarith)
  exact passage hm (show 0 < (1-w)/2 by linarith) hw (by ring) (by linarith) hc hb pass

theorem volume (hm : 0 < M) (h : M < L) {v : ℝ} (hv : v ∈ relaxedVolumes L) :
    ((M+1)/(L+1))^3*v ∈ physicalVolumes M := by
  obtain ⟨B,hc,hb,pass,rfl⟩ := hv
  exact ⟨_,copy_compact hc _,copy_connected hb _,scaled hm h hc hb pass,
    copy_volume hc (div_pos (by linarith) (by linarith))⟩

#print axioms inside_of_open
#print axioms inside_copy
#print axioms passage
#print axioms scaled
#print axioms volume

end
end OrourkeSofa.Remote.RelaxScale
