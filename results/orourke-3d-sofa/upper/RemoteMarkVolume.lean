import RemoteClassMax

/-!
# Retaining specified material and all poses at the same time

The protected subset can have positive measure. The additional
boundary which fixes the class of poses costs zero volume.
-/

namespace OrourkeSofa.Remote.MarkVolume

open Set MeasureTheory PoseClass
noncomputable section

variable {B Z : Set P} {v : ℝ} {p q : P}

theorem preserve (hc : IsCompact B) (hb : IsConnected B) (hz : IsClosed Z)
    (s : Z ⊆ B) (hv : vol Z ≤ v) (le : v ≤ vol B) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ Z ⊆ T ∧ vol T = v ∧ same B T := by
  obtain ⟨C,c,k,i,h,w⟩ := complete hc hb
  have z := Saturation.boundary w c k
  have l : vol (frontier C ∪ Z) ≤ v := by
    have j : volume (frontier C ∪ Z) ≤ volume Z := by
      simpa [z] using measure_union_le (μ:=volume) (frontier C) Z
    exact (ENNReal.toReal_mono (hc.of_isClosed_subset hz s).measure_ne_top j).trans hv
  have t : frontier C ∪ Z ⊆ C := union_subset
    (frontier_subset_closure.trans_eq c.isClosed.closure_eq) (s.trans i)
  obtain ⟨T,⟨a,b,g⟩,u,e⟩ := ProtectedSubset.interval c k z (isClosed_frontier.union hz)
    t l (le.trans (Grow.mono i c))
  have f := boundary_controls c (subset_union_left.trans u) g
  exact ⟨T,a,b,subset_union_right.trans u,e,compose h.1 f.1,compose f.2 h.2⟩

theorem pair (hc : IsCompact B) (hb : IsConnected B) (hp : p ∈ B) (hq : q ∈ B)
    (hv : 0 ≤ v) (le : v ≤ vol B) :
    ∃ T, IsCompact T ∧ IsConnected T ∧ p ∈ T ∧ q ∈ T ∧ vol T = v ∧ same B T := by
  have f : ({p,q} : Set P).Finite := (finite_singleton q).insert p
  have z : vol ({p,q} : Set P) = 0 := by rw [vol,f.countable.measure_zero,ENNReal.toReal_zero]
  obtain ⟨T,a,b,i,e,h⟩ := preserve hc hb f.isClosed
    (insert_subset hp (singleton_subset_iff.mpr hq)) (z.trans_le hv) le
  exact ⟨T,a,b,i (by simp),i (by simp),e,h⟩

#print axioms preserve
#print axioms pair

end
end OrourkeSofa.Remote.MarkVolume
