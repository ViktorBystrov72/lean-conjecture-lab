module

public import ConjectureLab.Orourke.RemoteGates

/-!
# The executable integer coefficient equals the geometric count

Both walks survive a change of vertex representation. Each retained
vertex keeps exactly the same label and the same cell index.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Discrete

open Set Relation RemoteGraph FiniteSearch

noncomputable section

variable {n : ℕ} (hn : 0 < n) (S : Finset (Index n))

abbrev Geom := Node (material hn) (orientations hn) (S : Set (Index n))

def toGeom (a : Vertex S) : Geom hn S := ⟨a.val,(retained_iff hn S a.val).mp a.property⟩
def toVertex (a : Geom hn S) : Vertex S := ⟨a.val,(retained_iff hn S a.val).mpr a.property⟩

lemma linked_iff : connected S ↔ (material hn).linked (S : Set (Index n)) := by
  rw [connected,SolidGrid.linked,Finset.coe_nonempty]
  have he : cubeEdge S = Meets (fun i : S => (material hn).cube i.val) := by
    funext i j
    exact propext (neighbors_iff hn i.val j.val)
  simp only [reachable_iff,he]
  rfl

lemma walk_forward {a b : Vertex S} (h : reachable (edge S) a b) :
    ReflTransGen (Meets (patch (material hn) (orientations hn))) (toGeom hn S a) (toGeom hn S b) := by
  exact ReflTransGen.lift (r:=edge S)
    (p:=Meets (patch (material hn) (orientations hn))) (toGeom hn S)
    (fun x y hxy => (touches_iff hn x.val.2 y.val.2).mp hxy) a b ((reachable_iff _).mp h)

lemma walk_back {a b : Geom hn S}
    (h : ReflTransGen (Meets (patch (material hn) (orientations hn))) a b) :
    reachable (edge S) (toVertex hn S a) (toVertex hn S b) := by
  exact (reachable_iff _).mpr (ReflTransGen.lift (p:=edge S)
    (r:=Meets (patch (material hn) (orientations hn))) (toVertex hn S)
    (fun x y hxy => (touches_iff hn x.val.2 y.val.2).mpr hxy) a b h)

theorem success_iff : success S ↔ accepted hn (S : Set (Index n)) := by
  constructor
  · rintro ⟨h,a,b,ha,e,hb,f,hw⟩
    exact ⟨(linked_iff hn S).mp h,toGeom hn S a,toGeom hn S b,ha,
      (starts_iff hn a.val.2).mp e,hb,(slab_iff hn S b.val.2 1).mp f,walk_forward hn S hw⟩
  · rintro ⟨h,a,b,ha,e,hb,f,hw⟩
    exact ⟨(linked_iff hn S).mpr h,toVertex hn S a,toVertex hn S b,ha,
      (starts_iff hn a.val.2).mpr e,hb,(slab_iff hn S b.val.2 1).mpr f,walk_back hn S hw⟩

theorem integer_count (hn : 0 < n) : coefficient n = countAt hn := by
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro T ht
    have h := le_best _ _ ((success_iff hn T).mp (Finset.mem_filter.mp ht).2)
    rwa [ncard_coe_finset] at h
  · obtain ⟨T,hT,he⟩ := realize (material hn) (orientations hn)
    let F := T.toFinite
    have h : success F.toFinset := by
      rw [success_iff hn,F.coe_toFinset]
      exact hT
    have hx : F.toFinset ∈ Finset.univ.filter (success (n:=n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hk : countAt hn = F.toFinset.card := he.symm.trans (T.ncard_eq_toFinset_card F)
    rw [hk]
    exact Finset.le_sup (f:=Finset.card) hx

end
end OrourkeSofa.Remote.Discrete
