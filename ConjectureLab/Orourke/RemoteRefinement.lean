module

public import ConjectureLab.Orourke.RemoteMaterial
public import ConjectureLab.Orourke.RemoteFacets
public import ConjectureLab.Orourke.RemoteDecode

/-!
# Refinement with no loss at the boundary

The tests on a parent use one selected child per selected parent.
Every intersection of fine cells remains an intersection upstairs.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGraph Relation

noncomputable section

variable {n : ℕ} (hn : 0 < n)

lemma twice_pos {m : ℕ} (hm : 0 < m) : 0 < 2*m := Nat.mul_pos (by decide) hm

lemma tol_parent (n : ℕ) : tol (2*n) + 2 * step (2*n) = tol n := by
  unfold tol step
  push_cast
  ring

def accepted (hn : 0 < n) (S : Set (Index n)) : Prop := Valid (material hn) (orientations hn) S

def countAt (hn : 0 < n) : ℕ := best (material hn) (orientations hn)

lemma count_le (hn : 0 < n) : countAt hn ≤ 6*n^3 :=
  (best_le (material hn) (orientations hn)).trans_eq (index_card n)

variable {S : Set (Index (2*n))}

set_option maxHeartbeats 800000 in
lemma linked_parent (hs : (material (twice_pos hn)).linked S) :
    (material hn).linked (parent '' S) := by
  let f : S → (parent '' S) := fun i => ⟨parent (n:=n) i.val,mem_image_of_mem _ i.property⟩
  refine ⟨hs.1.image _,?_⟩
  rintro ⟨_,i,hi,rfl⟩ ⟨_,j,hj,rfl⟩
  exact parent_walk (fun i : S => (material (twice_pos hn)).cube i)
    (fun i : (parent '' S) => (material hn).cube i) f (fun i => cube_parent (n:=n) i.val)
    (hs.2 ⟨i,hi⟩ ⟨j,hj⟩)

set_option maxHeartbeats 800000 in
lemma tests_parent (S : Set (Index (2*n))) (j : Facet (2*n)) :
    (∀ l, accepts l (tol (2*n)) (facetCenter j) ((material (twice_pos hn)).sites S) →
      accepts l (tol n) (facetCenter (faceParent j)) ((material hn).sites (parent '' S))) ∧
    (tall (tol (2*n)) (facetCenter j) ((material (twice_pos hn)).sites S) →
      tall (tol n) (facetCenter (faceParent j)) ((material hn).sites (parent '' S))) := by
  have pick (i : (parent '' S)) : ∃ t : S, parent (n:=n) t.val = i.val := by
    obtain ⟨t,ht,he⟩ := i.property
    exact ⟨⟨t,ht⟩,he⟩
  choose f hf using pick
  have hc : ∀ i, Near ((material hn).sites (parent '' S) i)
      ((material (twice_pos hn)).sites S (f i)) (step (2*n)/2) := by
    intro i
    change Near (siteAt i.val) (siteAt (f i).val) _
    rw [← hf i]
    exact site_parent (n:=n) (f i).val
  have h := transfer (a:=(material (twice_pos hn)).sites S)
    (b:=(material hn).sites (parent '' S)) (w:=tol (2*n)) f (step_nonneg (2*n))
    (facet_inside hn _ (facet_marked (faceParent j)))
    (facet_inside (twice_pos hn) _ (facet_marked j))
    (center_parent j) (fun i => cube_inside (twice_pos hn) i.val (cube_marked i.val)) hc
  rwa [tol_parent] at h

theorem accepted_parent (h : accepted (twice_pos hn) S) : accepted hn (parent '' S) := by
  obtain ⟨hs,a,b,ha,h₀,hb,h₁,hw⟩ := h
  let f : Node (material (twice_pos hn)) (orientations (twice_pos hn)) S →
      Node (material hn) (orientations hn) (parent '' S) :=
    fun v => ⟨(v.val.1,faceParent v.val.2),(tests_parent hn S v.val.2).1 _ v.property⟩
  exact ⟨linked_parent hn hs,f a,f b,ha,facet_parent a.val.2 h₀,hb,
    (tests_parent hn S b.val.2).2 h₁,
    parent_walk (patch (material (twice_pos hn)) (orientations (twice_pos hn)))
      (patch (material hn) (orientations hn)) f (fun v => facet_parent v.val.2) hw⟩

theorem refinement (hn : 0 < n) : countAt (twice_pos hn) ≤ 8 * countAt hn := by
  obtain ⟨S,hs,e⟩ := realize (material (twice_pos hn)) (orientations (twice_pos hn))
  have h := le_best (material hn) (orientations hn) (accepted_parent hn hs)
  exact e.ge.trans ((parent_count S).trans (Nat.mul_le_mul_left 8 h))

end
end OrourkeSofa.Remote
