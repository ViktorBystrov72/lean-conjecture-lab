import RemoteSolid
import RemoteSharpDiameter
import RemotePinch

/-!
# Passing solid blocks at prescribed volume

The approximation keeps all given protected motions, up to an
arbitrarily small loss of clearance. At large gaps solid blocks
have the sharp diameter supremum but cannot attain it.
-/

namespace OrourkeSofa.Remote.SolidPass

open Set Filter Topology MeasureTheory Metric Solid Limit LeftLimit Clearance
open RailFrame RailBody Distant
noncomputable section

variable {B Z : Set P} {M v r s ε : ℝ} {p q : P}

theorem positive (h : Block B) : 0 < vol B := by
  have z := isOpen_interior.measure_pos volume h.inside.nonempty
  exact ENNReal.toReal_pos (z.trans_le (measure_mono interior_subset)).ne'
    h.cubes.compact.measure_ne_top

theorem approximate (c : IsCompact B) (k : IsConnected B)
    (z : IsClosed Z) (i : Z ⊆ B) (l : vol Z < v) (h : v ≤ vol B) (he : 0 < ε) :
    ∃ K, Block K ∧ Z ⊆ interior K ∧ vol K = v ∧
      (∀ x ∈ K, ∃ b ∈ B, dist x b < ε) ∧
      ∀ b ∈ B, ∃ x ∈ B, x ∈ interior K ∧ dist b x < ε := by
  let U := ⋃ b ∈ B, ball b ε
  have op : IsOpen U := isOpen_biUnion (fun _ _ => isOpen_ball)
  have near : ∀ x ∈ B, closedBall x (ε/2) ⊆ U := by
    intro x hx y hy
    exact mem_iUnion₂.mpr ⟨x,hx,mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (half_lt_self he))⟩
  obtain ⟨K,b,t,u,e,f⟩ := fill c k op (half_pos he) near z i l h
  refine ⟨K,b,t,e,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,i⟩ := mem_iUnion₂.mp (u hy)
    exact ⟨x,hx,mem_ball.mp i⟩
  intro y hy
  obtain ⟨x,hx,j,a⟩ := f y hy
  exact ⟨x,hx,j,a.trans (half_lt_self he)⟩

theorem same_paths (c : IsCompact B) (k : IsConnected B)
    (z : IsClosed Z) (i : Z ⊆ B) (l : vol Z < v) (h : v ≤ vol B) (hr : 0 < r) :
    ∃ K, Block K ∧ Z ⊆ interior K ∧ vol K = v ∧
      ∀ M, passes M r B → passes M (r/2) K := by
  obtain ⟨K,b,t,e,a,_⟩ := approximate c k z i l h (show 0 < r/4 by positivity)
  refine ⟨K,b,t,e,fun _ g => Grow.nearby_passes hr g ?_⟩
  intro y hy
  obtain ⟨x,hx,j⟩ := a y hy
  exact ⟨x,hx,mem_closedBall.mpr j.le⟩

theorem interval (hm : 0 < M) :
    (∃ K, Block K ∧ vol K = v ∧ ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ passes M r K) ↔
      v ∈ Ioo 0 (openAt M) := by
  constructor
  · rintro ⟨K,k,rfl,r,hr,hs,p⟩
    have a : vol K ∈ openVolumes M := by
      rw [open_iff_robust hm]
      exact ⟨r,hr,hs,K,k.cubes.compact,k.connected,p,rfl⟩
    rw [Grow.interval hm] at a
    exact ⟨positive k,a.2⟩
  rintro ⟨hv,hi⟩
  have a : v ∈ openVolumes M := by rw [Grow.interval hm]; exact ⟨hv.le,hi⟩
  rw [open_iff_robust hm] at a
  obtain ⟨r,hr,hs,T,c,k,p,e⟩ := a
  obtain ⟨K,b,_,f,g⟩ := same_paths c k isClosed_empty (empty_subset T)
    (by simpa [vol] using hv) e.ge hr
  exact ⟨K,b,f,r/2,half_pos hr,by linarith,g _ p⟩

theorem strict (hm : D-2 ≤ M) (k : IsConnected B) (pass : physicalContinuum M B)
    (dense : B ⊆ closure (interior B)) (conn : IsPreconnected (interior B))
    (hp : p ∈ B) (hq : q ∈ B) : sqDist p q < 33 := by
  obtain ⟨h,t⟩ := Compression.room_of_target hm le_rfl
  exact (SharpDiameter.relax_bound hm k pass p hp q hq).lt_of_ne (fun d =>
    Pinch.disconnected_interior h t pass k hp hq d dense conn)

theorem marked (c : IsCompact B) (k : IsConnected B) (hp : p ∈ B) (hq : q ∈ B)
    (hr : 0 < r) (hv : 0 < v) (h : v ≤ vol B) :
    ∃ K, Block K ∧ p ∈ interior K ∧ q ∈ interior K ∧ vol K = v ∧
      ∀ M, passes M r B → passes M (r/2) K := by
  have f : ({p,q} : Set P).Finite := (finite_singleton q).insert p
  have z : vol ({p,q} : Set P) = 0 := by rw [vol,f.countable.measure_zero,ENNReal.toReal_zero]
  obtain ⟨K,b,t,e,a⟩ := same_paths c k f.isClosed (insert_subset hp (singleton_subset_iff.mpr hq))
    (z.trans_lt hv) h hr
  exact ⟨K,b,t (by simp),t (by simp),e,a⟩

theorem approach (hs : s < 33) (hv : 0 < v) (h : v < vol body) :
    ∃ K, Block K ∧ vol K = v ∧ (∃ p ∈ interior K, ∃ q ∈ interior K, s < sqDist p q) ∧
      ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ M, D-2 ≤ M → passes M r K := by
  have a : Continuous (fun w : ℝ => w^2*33) := by fun_prop
  have b : Continuous (fun w : ℝ => w^3*vol body) := by fun_prop
  have ex : ∀ᶠ w in 𝓝[<] (1:ℝ), 0 < w ∧ w < 1 ∧ s < w^2*33 ∧ v < w^3*vol body := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds ((a.tendsto 1).eventually (lt_mem_nhds
        (show s < (1:ℝ)^2*33 by simpa using hs))),
      mem_nhdsWithin_of_mem_nhds ((b.tendsto 1).eventually (lt_mem_nhds
        (show v < (1:ℝ)^3*vol body by simpa using h)))] with w u j i g
    exact ⟨j,u,i,g⟩
  obtain ⟨w,hw,lo,large,enough⟩ := ex.exists
  let r := (1-w)/2
  have hr : 0 < r := by unfold r; linarith
  have ht : r < 1/2 := by unfold r; linarith
  have eq : w = 1-2*r := by unfold r; ring
  have pass (M : ℝ) (m : D-2 ≤ M) : passes M r (copyAt w body) := by
    have hm := (Compression.room_of_target m le_rfl).1
    exact insert_margin_pos hm hr.le hw eq
      (show w*Margins.lengthAt M r = M+2*r by
        unfold Margins.lengthAt
        rw [← eq,mul_div_cancel₀ _ hw.ne'])
      (RailTravel.through (m.trans (Margins.length_increases hm hr.le ht)))
  have hvol : v ≤ vol (copyAt w body) := by rw [copy_volume properties.1 hw]; exact enough.le
  obtain ⟨K,k,i,j,e,g⟩ := marked (copy_compact properties.1 w) (copy_connected properties.2 w)
    (mem_image_of_mem _ tips.1) (mem_image_of_mem _ tips.2) hr hv hvol
  refine ⟨K,k,e,⟨_,i,_,j,?_⟩,r/2,by linarith,by linarith,fun M m => g M (pass M m)⟩
  rw [SharpDiameter.squared,RailBody.length]
  exact large

#print axioms positive
#print axioms approximate
#print axioms same_paths
#print axioms interval
#print axioms strict
#print axioms marked
#print axioms approach

end
end OrourkeSofa.Remote.SolidPass
