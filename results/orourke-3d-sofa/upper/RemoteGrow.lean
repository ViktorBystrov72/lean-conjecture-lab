import RemoteLeftLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Measure.Real

/-!
# Every smaller volume occurs in the open corridor

A compact connected set can be replaced, in any prescribed neighborhood,
by compact connected sets of all smaller volumes. Grow closed balls
about centers of the original set, retaining all the previous material.
-/

namespace OrourkeSofa.Remote.Grow

open Set Filter Topology MeasureTheory Metric Clearance Limit LeftLimit
noncomputable section

variable {B K U : Set P} {x y : P} {r v M : ℝ}

theorem mono (i : B ⊆ K) (k : IsCompact K) : vol B ≤ vol K :=
  ENNReal.toReal_mono k.measure_ne_top (measure_mono i)

theorem volume_ball (x : P) (hr : 0 ≤ r) : vol (closedBall x r) = (2*r)^3 := by
  rw [vol,Real.volume_pi_closedBall x hr,ENNReal.toReal_ofReal (by positivity),Fintype.card_fin]

theorem add_ball (k : IsCompact K) (x : P) (hr : 0 ≤ r) :
    vol (K ∪ closedBall x r) + vol (K ∩ closedBall x r) = vol K + (2*r)^3 := by
  rw [← volume_ball x hr]
  exact measureReal_union_add_inter isClosed_closedBall.measurableSet
    k.measure_ne_top (isCompact_closedBall x r).measure_ne_top

theorem dist_bound (k : IsCompact K) (x : P) {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    dist (vol (K ∪ closedBall x s)) (vol (K ∪ closedBall x t)) ≤
      dist ((2*s)^3) ((2*t)^3) := by
  have i : closedBall x s ⊆ closedBall x t := closedBall_subset_closedBall h
  have a := mono (union_subset_union (Subset.refl K) i) (k.union (isCompact_closedBall _ _))
  have b := mono (inter_subset_inter (Subset.refl K) i) (k.inter_right isClosed_closedBall)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr a)]
  exact le_trans (by linarith only [b,add_ball k x hs,add_ball k x (hs.trans h)] :
    -(vol (K ∪ closedBall x s)-vol (K ∪ closedBall x t)) ≤ -((2*s)^3-(2*t)^3))
    (neg_le_abs _)

theorem volume_cont (k : IsCompact K) (x : P) (r : ℝ) :
    ContinuousOn (fun s => vol (K ∪ closedBall x s)) (Icc 0 r) := by
  apply Metric.continuousOn_iff.mpr
  intro t ht ε he
  have c : Continuous (fun s : ℝ => (2*s)^3) := by fun_prop
  obtain ⟨δ,hd,g⟩ := Metric.continuous_iff.mp c t ε he
  refine ⟨δ,hd,?_⟩
  intro s hs h
  rcases le_total s t with l|l
  · exact (dist_bound k x hs.1 l).trans_lt (g s h)
  · rw [dist_comm]
    exact (dist_bound k x ht.1 l).trans_lt (by rw [dist_comm]; exact g s h)

def piece (U : Set P) (K : Set P) : Prop := IsCompact K ∧ IsConnected K ∧ K ⊆ U

def below (U : Set P) (v : ℝ) (K : Set P) : Prop := piece U K ∧ vol K < v

theorem attach (k : piece U K) (xk : x ∈ K) (hr : 0 ≤ r) (sub : closedBall x r ⊆ U) :
    piece U (K ∪ closedBall x r) :=
  ⟨k.1.union (isCompact_closedBall _ _),
    IsConnected.union ⟨x,xk,mem_closedBall_self hr⟩ k.2.1 (isConnected_closedBall hr),
    union_subset k.2.2 sub⟩

theorem extend (miss : ¬∃ C, piece U C ∧ vol C = v) (k : below U v K)
    (xk : x ∈ K) (hr : 0 ≤ r) (sub : closedBall x r ⊆ U) : below U v (K ∪ closedBall x r) := by
  refine ⟨attach k.1 xk hr sub,?_⟩
  by_contra! big
  have a : vol (K ∪ closedBall x 0) ≤ v := by
    rw [closedBall_zero,union_eq_self_of_subset_right (singleton_subset_iff.mpr xk)]
    exact k.2.le
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc hr (volume_cont k.1.1 x r) ⟨a,big⟩
  exact miss ⟨_,attach k.1 xk hs.1 ((closedBall_subset_closedBall hs.2).trans sub),e⟩

def extendFrom (U : Set P) (v : ℝ) (x y : P) : Prop :=
  ∀ K : Set P, below U v K → x ∈ K → ∃ L, below U v L ∧ K ⊆ L ∧ y ∈ L

theorem extend_to (hb : IsConnected B) (hr : 0 < r) (sub : ∀ p ∈ B, closedBall p r ⊆ U)
    (miss : ¬∃ C, piece U C ∧ vol C = v) (hx : x ∈ B) (hy : y ∈ B) : extendFrom U v x y := by
  have step {p q : P} (hp : p ∈ B) (h : dist q p < r) : extendFrom U v p q := by
    intro K k pk
    exact ⟨_,extend miss k pk hr.le (sub p hp),subset_union_left,
      Or.inr (mem_closedBall.mpr h.le)⟩
  refine hb.2.induction₂' (extendFrom U v) ?_ ?_ hx hy
  · intro p hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr),self_mem_nhdsWithin]
      with q h hq
    exact ⟨step hp h,step hq (by rw [dist_comm]; exact h)⟩
  · intro p q z _ _ _ a b K k pk
    obtain ⟨L,l,i,ql⟩ := a K k pk
    obtain ⟨T,t,j,zt⟩ := b L l ql
    exact ⟨T,t,i.trans j,zt⟩

theorem fill (hc : IsCompact B) (hb : IsConnected B) (hr : 0 < r)
    (sub : ∀ p ∈ B, closedBall p r ⊆ U) (hv : 0 ≤ v) (le : v ≤ vol B) :
    ∃ K, piece U K ∧ vol K = v := by
  obtain ⟨x,hx⟩ := hb.nonempty
  have start : piece U {x} := ⟨isCompact_singleton,isConnected_singleton,
    singleton_subset_iff.mpr (sub x hx (mem_closedBall_self hr.le))⟩
  have zero : vol {x} = 0 := by simp [vol]
  rcases hv.eq_or_lt with e|e
  · exact ⟨_,start,zero.trans e⟩
  by_contra miss
  have finite (S : Set P) (f : S.Finite) (s : S ⊆ B) :
      ∃ K, below U v K ∧ x ∈ K ∧ ∀ p ∈ S, ball p r ⊆ K := by
    induction S, f using Set.Finite.induction_on with
    | empty => exact ⟨_,⟨start,zero.trans_lt e⟩,mem_singleton x,by simp⟩
    | @insert p S _ _ ih =>
      obtain ⟨hp,i⟩ := insert_subset_iff.mp s
      obtain ⟨K,k,xk,g⟩ := ih i
      obtain ⟨L,l,j,pl⟩ := extend_to hb hr sub miss hx hp K k xk
      refine ⟨_,extend miss l pl hr.le (sub p hp),Or.inl (j xk),?_⟩
      rintro q (rfl|hq) z hz
      · exact Or.inr (ball_subset_closedBall hz)
      · exact Or.inl (j (g q hq hz))
  obtain ⟨S,i,f,j⟩ := hc.finite_cover_balls hr
  obtain ⟨K,k,_,s⟩ := finite S f i
  have b : B ⊆ K := j.trans (iUnion₂_subset s)
  exact k.2.not_ge (le.trans (mono b k.1.1))

theorem inherit_safe {g : MatrixPose} {F : P → Prop} (hr : 0 < r) (hg : g.1 ∈ SO)
    (h : safe r F (applyPose g x)) (near : y ∈ closedBall x (r/4)) :
    safe (r/2) F (applyPose g y) := by
  have coord (i : Fin 3) : |y i-x i| ≤ r/4 := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff (by positivity : 0 ≤ r/4)).mp (mem_closedBall.mp near) i
  have small : sqDist 0 (y-x) ≤ (r/2)^2 := by
    simp only [sqDist,Pi.zero_apply,Pi.sub_apply,sub_zero]
    linarith only [sq_coord (coord 0),sq_coord (coord 1),sq_coord (coord 2),sq_nonneg r]
  have b (i) : -(r/2) ≤ applyPose g y i-applyPose g x i ∧
      applyPose g y i-applyPose g x i ≤ r/2 := by
    simp only [applyPose,Pi.add_apply,add_sub_add_right_eq_sub]
    have w := Clamp.rotated_bound (by positivity) small hg i
    rw [Matrix.mulVec_sub,Pi.sub_apply,abs_le] at w
    exact w
  obtain ⟨a₀,a₁⟩ := b 0
  obtain ⟨c₀,c₁⟩ := b 1
  obtain ⟨e₀,e₁⟩ := b 2
  intro i j k hi hi' hj hj' hk hk'
  apply h <;> linarith

theorem nearby_passes (hr : 0 < r) (pass : passes M r B)
    (near : ∀ y ∈ K, ∃ x ∈ B, y ∈ closedBall x (r/4)) : passes M (r/2) K := by
  obtain ⟨g,t,en,ex,path⟩ := pass
  refine ⟨g,t,?_,?_,path.mono ?_⟩
  · intro y hy
    obtain ⟨x,hx,e⟩ := near y hy
    exact inherit_safe hr path.source_mem.1 (en x hx) e
  · intro y hy
    obtain ⟨x,hx,e⟩ := near y hy
    exact inherit_safe hr path.target_mem.1 (ex x hx) e
  · intro z hz
    refine ⟨hz.1,?_⟩
    intro y hy
    obtain ⟨x,hx,e⟩ := near y hy
    exact inherit_safe hr hz.1 (hz.2 x hx) e

theorem smaller (hm : 0 < M) {w : ℝ} (h : w ∈ openVolumes M) (hv : 0 ≤ v) (le : v ≤ w) :
    v ∈ openVolumes M := by
  rw [open_iff_robust hm] at h ⊢
  obtain ⟨r,hr,hs,B,hc,hb,pass,rfl⟩ := h
  let U := {y | ∃ x ∈ B, y ∈ closedBall x (r/4)}
  have sub : ∀ p ∈ B, closedBall p (r/4) ⊆ U := fun p hp _ hq => ⟨p,hp,hq⟩
  obtain ⟨K,k,e⟩ := fill hc hb (by positivity) sub hv le
  exact ⟨r/2,by linarith,by linarith,K,k.1,k.2.1,
    nearby_passes hr pass (fun _ hy => k.2.2 hy),e⟩

theorem interval (hm : 0 < M) : openVolumes M = Ico 0 (openAt M) := by
  ext v
  constructor
  · intro h
    have lo : 0 ≤ v := by
      obtain ⟨_,_,_,rfl,_⟩ := h
      exact ENNReal.toReal_nonneg
    exact ⟨lo,by rw [openAt,RightLimit.open_sup hm]; exact RightLimit.strict_open hm h⟩
  · rintro ⟨lo,hi⟩
    have ne : (openVolumes M).Nonempty := by
      by_contra! e
      have a := (LeftLimit.squeeze hm).1
      rw [openAt,e,Real.sSup_empty] at a
      exact lt_irrefl _ a
    obtain ⟨w,h,lt⟩ := exists_lt_of_lt_csSup ne hi
    exact smaller hm h lo lt.le

#print axioms mono
#print axioms volume_ball
#print axioms add_ball
#print axioms dist_bound
#print axioms volume_cont
#print axioms attach
#print axioms extend
#print axioms extend_to
#print axioms fill
#print axioms inherit_safe
#print axioms nearby_passes
#print axioms smaller
#print axioms interval

end
end OrourkeSofa.Remote.Grow
