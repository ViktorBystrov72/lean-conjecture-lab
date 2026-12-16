import RemoteSafeCore
import RemoteShave

/-!
# Boundaries of maximizing bodies

For every model in which adding material from the open core preserves
a witness, a maximizing compact connected body has null boundary. Every
smaller volume can then be realized by a connected subset of that body.
-/

namespace OrourkeSofa.Remote.Saturation

open Set Metric MeasureTheory Filter SafeCore Limit
noncomputable section

variable {B : Set P} {v M : ℝ} {p : P}

def saturated (B : Set P) : Prop :=
  ∀ T, Grow.piece (B ∪ core B) T → B ⊆ T → vol T ≤ vol B

theorem ordinary (hm : 0 < M) (pass : travels M B) (e : vol B = Margins.valueAt M) :
    saturated B := by
  rintro T ⟨c,k,h⟩ _
  rw [e]
  exact le_csSup (Transfer.bounded hm) ⟨T,c,k,SafeCore.passage hm h pass,rfl⟩

theorem relaxed (hm : 0 < M) (pass : physicalContinuum M B)
    (e : vol B = LeftLimit.relaxedAt M) : saturated B := by
  rintro T ⟨c,k,h⟩ _
  rw [e]
  exact (LeftLimit.maximum hm).1.2 ⟨T,c,k,SafeCore.trace hm h pass,rfl⟩

theorem filled (s : saturated B) (hc : IsCompact B) (hb : IsConnected B)
    (hp : p ∈ B) (g : p ∈ core B) : p ∈ interior B := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ((opened B).mem_nhds g)
  have k := Grow.attach (U:=B ∪ core B) ⟨hc,hb,subset_union_left⟩ hp hr.le
    (sub.trans subset_union_right)
  have m := s _ k subset_union_left
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds _ hr) ?_
  intro y hy
  by_contra bad
  have pos := (isOpen_ball.sdiff hc.isClosed).measure_pos volume
    (show (ball p r \ B).Nonempty from ⟨y,hy,bad⟩)
  have i : ball p r \ B ⊆ (B ∪ closedBall p r) \ B :=
    fun _ h => ⟨Or.inr (ball_subset_closedBall h.1),h.2⟩
  have j := pos.trans_le (measure_mono i)
  have t := ENNReal.toReal_pos j.ne' (measure_ne_top_of_subset sdiff_subset
    (show volume (B ∪ closedBall p r) ≠ ⊤ from k.1.measure_ne_top))
  change 0 < volume.real ((B ∪ closedBall p r) \ B) at t
  rw [measureReal_sdiff subset_union_left hc.measurableSet k.1.measure_ne_top] at t
  exact (sub_pos.mp t).not_ge m

theorem boundary (s : saturated B) (hc : IsCompact B) (hb : IsConnected B) :
    volume (frontier B) = 0 := by
  rw [frontier,hc.isClosed.closure_eq]
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((full hc).mono fun _ a h => h.2 (filled s hc hb h.1 (a h.1)))

theorem octant (s : saturated B) (hc : IsCompact B) (hb : IsConnected B) (h : p ∈ frontier B) :
    ∃ R ∈ SO, ¬SafeCore.brackets B p R := by
  rw [frontier,hc.isClosed.closure_eq] at h
  by_contra! e
  exact h.2 (filled s hc hb h.1 e)

theorem subset (s : saturated B) (hc : IsCompact B) (hb : IsConnected B)
    (hv : 0 ≤ v) (h : v ≤ vol B) : ∃ T, Grow.piece B T ∧ vol T = v :=
  Shave.trim hc hb (Subset.refl B) isOpen_interior interior_subset
    ((full hc).mono fun _ a hp => filled s hc hb hp (a hp)) hv h

#print axioms ordinary
#print axioms relaxed
#print axioms filled
#print axioms boundary
#print axioms octant
#print axioms subset

end
end OrourkeSofa.Remote.Saturation
