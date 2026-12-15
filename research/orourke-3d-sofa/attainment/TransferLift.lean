import SwitchBoundary

/-!
# Replacing one local label by the other on components

If a continuous map from a local part of A into B preserves the
B-component at switches, opposite colors cannot approach the switch.
-/

open Set Metric Relation Topology Filter

namespace OrourkeSofa.SwitchBoundary

open Labels
variable {X : Type*} [MetricSpace X]

lemma same_piece {B J H : Set X} (hj : IsClosed J) (hh : IsClosed H)
    (cov : J ∪ H = B) (dis : Disjoint J H) {q z : X} (hb : q ∈ B)
    (hz : z ∈ connectedComponentIn B q) : q ∈ J ↔ z ∈ J := by
  have sub : connectedComponentIn B q ⊆ J ∪ H := cov.symm ▸ connectedComponentIn_subset B q
  have empty : connectedComponentIn B q ∩ (J ∩ H) = ∅ := by rw [dis.inter_eq,inter_empty]
  have m := mem_connectedComponentIn hb
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      isPreconnected_connectedComponentIn _ _ hj hh sub empty with h|h
  · exact iff_of_true (h m) (h hz)
  · exact iff_of_false (fun j => disjoint_left.mp dis j (h m))
      (fun j => disjoint_left.mp dis j (h hz))

/-- Relative clopen parts can be transported back through a local
component-preserving map, even when the labels are disconnected. -/
theorem no_transfer_lift {S A B O : Set X} {p : X} {c : X → Prop}
    (ha : IsCompact A) (hb : IsCompact B)
    (na : NullFamily A) (nb : NullFamily B)
    (ca : ConstantOnComponents A c) (cb : ConstantOnComponents B c)
    (conn : IsPreconnected S) (cov : S ⊆ A ∪ B)
    (hp : p ∈ Switch S A B)
    (lim : p ∈ closure {q | q ∈ Switch S A B ∧ ¬(c q ↔ c p)})
    (ho : IsOpen O) (hpo : p ∈ O)
    (f : X → X) (cont : ContinuousOn f (A ∩ O))
    (map : MapsTo f (A ∩ O) B)
    (fix : ∀ x ∈ A ∩ O, x ∈ B → f x ∈ connectedComponentIn B x) :
    False := by
  have small := small_near ha na ca p (ho.mem_nhds hpo)
  have tiny := small_near hb nb cb p small
  obtain ⟨q,hq,mem,diff⟩ := mem_closure_iff_nhds.mp lim _ tiny
  have qb := mem.2.2
  obtain ⟨U,V,hu,hv,uv,disc,out,avoid⟩ :=
    split_label ha (closed_component hb qb) ho.isClosed_compl (by
      intro r ra rc t _ tc tm
      have bad : ¬ (c r ↔ c p) := fun e => diff ((cb q qb r rc).trans e)
      exact tc (hq qb diff rc ra bad tm))
  have sub : U ⊆ A ∩ O := by
    intro u h
    have memU : u ∈ U ∪ V := Or.inl h
    exact ⟨uv ▸ memU, Classical.byContradiction (fun n => disjoint_left.mp out n h)⟩
  obtain ⟨J,H,hj,hh,jh,djh,away,here⟩ :=
    split_label hb (isClosed_singleton (x := q)) (hv.union (isClosed_singleton (x := p))) (by
      rintro r _ eq z _ (zv|zp) same
      · obtain rfl : r = q := eq
        exact disjoint_left.mp avoid same zv
      · obtain rfl : r = q := eq
        obtain rfl : z = p := zp
        exact diff (cb _ qb _ same))
  have agree (u : X) (h : u ∈ U) (m : u ∈ B) :
      u ∈ J ↔ f u ∈ J := same_piece hj hh jh djh m (fix u (sub h) m)
  have cj := (cont.mono sub).preimage_isClosed_of_isClosed hu hj
  have ch := (cont.mono sub).preimage_isClosed_of_isClosed hu hh
  let L := J ∪ (U ∩ f ⁻¹' J)
  let R := H ∪ (V ∪ (U ∩ f ⁻¹' H))
  have cover : S ⊆ L ∪ R := by
    intro z hz
    have m := cov hz
    rw [← uv,← jh] at m
    rcases m with (u|v)|(j|k)
    · have h := map (sub u)
      rw [← jh] at h
      exact h.elim (fun a => Or.inl (Or.inr ⟨u,a⟩))
        (fun a => Or.inr (Or.inr (Or.inr ⟨u,a⟩)))
    · exact Or.inr (Or.inr (Or.inl v))
    · exact Or.inl (Or.inl j)
    · exact Or.inr (Or.inl k)
  have d : Disjoint L R := by
    apply disjoint_left.mpr
    rintro z (j|⟨u,j⟩) (k|v|⟨u',k⟩)
    · exact disjoint_left.mp djh j k
    · exact disjoint_left.mp away (Or.inl v) j
    · have bz : z ∈ B := jh ▸ (show z ∈ J ∪ H from Or.inl j)
      exact disjoint_left.mp djh ((agree z u' bz).mp j) k
    · have bz : z ∈ B := jh ▸ (show z ∈ J ∪ H from Or.inr k)
      exact disjoint_left.mp djh ((agree z u bz).mpr j) k
    · exact disjoint_left.mp disc u v
    · exact disjoint_left.mp djh j k
  have empty : S ∩ (L ∩ R) = ∅ := by rw [d.inter_eq,inter_empty]
  have qp : q ∈ J ∪ H := jh.symm ▸ qb
  have qL : q ∈ L := Or.inl (qp.resolve_right (disjoint_left.mp here (mem_singleton q)))
  have pR : p ∈ R := by
    have pp : p ∈ J ∪ H := jh.symm ▸ hp.2.2
    exact Or.inl (pp.resolve_left (disjoint_left.mp away (Or.inr (mem_singleton p))))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _ (hj.union cj)
      (hh.union (hv.union ch)) cover empty with s|s
  · exact disjoint_left.mp d (s hp.1) pR
  · exact disjoint_left.mp d qL (s mem.1)

#print axioms no_transfer_lift

end OrourkeSofa.SwitchBoundary
