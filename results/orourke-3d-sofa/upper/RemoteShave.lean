import RemoteGrow

/-!
# Removing volume without losing connectedness

Replace the material in an open ball by the whole sphere. The
sphere reconnects everything left outside, even for non-path-connected
bodies and overlapping balls. Its volume is zero.
-/

namespace OrourkeSofa.Remote.Shave

open Set Metric MeasureTheory Filter Topology Grow
noncomputable section

variable {K B U V : Set P} {x : P} {r v : ℝ}

def cut (K : Set P) (x : P) (r : ℝ) := (K ∪ closedBall x r) \ ball x r

theorem split (K : Set P) (x : P) (r : ℝ) :
    cut K x r = (K \ ball x r) ∪ sphere x r := by
  rw [cut,union_sdiff_distrib,closedBall_sdiff_ball]

theorem compact (k : IsCompact K) (x : P) (r : ℝ) : IsCompact (cut K x r) :=
  (k.union (isCompact_closedBall x r)).inter_right isOpen_ball.isClosed_compl

theorem inside (K : Set P) (x : P) (r : ℝ) : sphere x r ⊆ cut K x r := by
  rw [split]
  exact subset_union_right

theorem outside (p : P) (h : p ∈ cut K x r) (n : p ∉ sphere x r) :
    p ∉ closedBall x r := by
  intro i
  apply n
  rw [← closedBall_sdiff_ball]
  exact ⟨i,h.2⟩

theorem cross (k : IsConnected (K ∪ closedBall x r)) (u : IsOpen U) (w : IsOpen V)
    (s : cut K x r ⊆ U ∪ V) (i : (cut K x r ∩ U).Nonempty)
    (j : (cut K x r ∩ V).Nonempty) (e : ¬(sphere x r ∩ V).Nonempty) :
    (cut K x r ∩ (U ∩ V)).Nonempty := by
  have off (p : P) (h : p ∈ cut K x r) (l : p ∈ V) : p ∉ closedBall x r :=
    outside p h (fun m => e ⟨p,m,l⟩)
  have cover : K ∪ closedBall x r ⊆ (U ∪ ball x r) ∪ (V \ closedBall x r) := by
    intro p hp
    by_cases a : p ∈ ball x r
    · exact Or.inl (Or.inr a)
    have b : p ∈ cut K x r := ⟨hp,a⟩
    exact (s b).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨h,off p b h⟩)
  obtain ⟨p,hp,pu⟩ := i
  obtain ⟨q,hq,qv⟩ := j
  obtain ⟨z,hz,zu,zv,n⟩ := k.2 _ _ (u.union isOpen_ball) (w.sdiff isClosed_closedBall)
    cover ⟨p,hp.1,Or.inl pu⟩ ⟨q,hq.1,qv,off q hq qv⟩
  have t : z ∉ ball x r := fun h => n (ball_subset_closedBall h)
  exact ⟨z,⟨hz,t⟩,zu.resolve_right t,zv⟩

theorem connected (k : IsConnected K) (hr : 0 ≤ r) (hit : (K ∩ ball x r).Nonempty) :
    IsConnected (cut K x r) := by
  have h := IsConnected.union (hit.mono (inter_subset_inter_right K ball_subset_closedBall))
    k (isConnected_closedBall hr)
  have f := isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [P]) x hr
  refine ⟨f.nonempty.mono (inside K x r),?_⟩
  intro A C a c cover i j
  by_cases e : (sphere x r ∩ C).Nonempty
  · by_cases d : (sphere x r ∩ A).Nonempty
    · obtain ⟨p,hp,g⟩ := f.2 _ _ a c ((inside K x r).trans cover) d e
      exact ⟨p,inside K x r hp,g⟩
    · rw [inter_comm A C]
      exact cross h c a (cover.trans_eq (union_comm _ _)) j i d
  · exact cross h a c cover i j e

theorem same_volume (x : P) (r : ℝ) : volume (ball x r) = volume (closedBall x r) := by
  rcases lt_trichotomy r 0 with h|h|h
  · rw [ball_eq_empty.mpr h.le,closedBall_eq_empty.mpr h]
  · simp [h]
  rw [Real.volume_pi_ball x h,Real.volume_pi_closedBall x h.le]

theorem shell (x : P) (r : ℝ) : volume (sphere x r) = 0 := by
  rw [← closedBall_sdiff_ball,
    measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      (measure_ne_top_of_subset ball_subset_closedBall (isCompact_closedBall _ _).measure_ne_top),
    same_volume,tsub_self]

theorem formula (k : IsCompact K) (x : P) (hr : 0 ≤ r) :
    vol (cut K x r) = vol (K ∪ closedBall x r) - (2*r)^3 := by
  have i : ball x r ⊆ K ∪ closedBall x r := ball_subset_closedBall.trans subset_union_right
  change volume.real ((K ∪ closedBall x r) \ ball x r) = _
  rw [measureReal_sdiff i measurableSet_ball (k.union (isCompact_closedBall _ _)).measure_ne_top,
    ← volume_ball x hr,measureReal_def,measureReal_def,same_volume]
  rfl

theorem varying (k : IsCompact K) (x : P) (r : ℝ) :
    ContinuousOn (fun s => vol (cut K x s)) (Icc 0 r) :=
  ((volume_cont k x r).sub (show ContinuousOn (fun s : ℝ => (2*s)^3) (Icc 0 r) by fun_prop)).congr
    (fun _ h => formula k x h.1)

theorem unchanged (miss : ¬(K ∩ ball x r).Nonempty) :
    vol (cut K x r) = vol K := by
  have e : K \ ball x r = K := Subset.antisymm sdiff_subset
    (fun p hp => ⟨hp,fun h => miss ⟨p,hp,h⟩⟩)
  rw [split,e]
  apply measureReal_congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (shell x r)] with p hp
  exact or_iff_left hp

variable {A : Set P → Prop}

/-- Conditions maintained through all the cuts in an open set U. -/
def stable (U : Set P) (A : Set P → Prop) :=
  (∀ K, A K → IsCompact K) ∧ ∀ {K x r}, A K → 0 ≤ r → closedBall x r ⊆ U →
    (K ∩ ball x r).Nonempty → A (cut K x r)

theorem less (m : stable U A) (h : A K) (large : v < vol K) (hr : 0 ≤ r)
    (sub : closedBall x r ⊆ U) (small : vol (cut K x r) ≤ v) :
    ∃ T, A T ∧ vol T = v := by
  have a : vol (cut K x 0) = vol K := unchanged (by simp)
  obtain ⟨s,hs,t⟩ := intermediate_value_Icc' hr (varying (m.1 _ h) x r) ⟨small,large.le.trans_eq a.symm⟩
  have hit : (K ∩ ball x s).Nonempty := by
    by_contra z
    exact large.ne (t.symm.trans (unchanged z))
  exact ⟨_,m.2 h hs.1 ((closedBall_subset_closedBall hs.2).trans sub) hit,t⟩

/-- Unless the target has been reached, a whole ball can be emptied
up to an exceptional set of measure zero. It may overlap earlier cuts. -/
theorem hollow (m : stable U A) (miss : ¬∃ T, A T ∧ vol T = v) (h : A K)
    (large : v < vol K) (hr : 0 ≤ r) (sub : closedBall x r ⊆ U) :
    ∃ L, A L ∧ v < vol L ∧ ∀ᵐ p ∂volume, p ∈ L → p ∈ K ∧ p ∉ ball x r := by
  by_cases hit : (K ∩ ball x r).Nonempty
  · refine ⟨cut K x r,m.2 h hr sub hit,
      lt_of_not_ge (fun l => miss (less m h large hr sub l)),?_⟩
    rw [split]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (shell x r)] with p hp i
    exact i.resolve_right hp
  · exact ⟨K,h,large,Eventually.of_forall fun p hp => ⟨hp,fun l => hit ⟨p,hp,l⟩⟩⟩

theorem many (m : stable U A) (miss : ¬∃ T, A T ∧ vol T = v) (h : A B)
    (large : v < vol B) (f : P → ℝ) (S : Finset P)
    (safe : ∀ x ∈ S, 0 < f x ∧ closedBall x (f x) ⊆ U) :
    ∃ L, A L ∧ v < vol L ∧
      ∀ᵐ p ∂volume, p ∈ L → p ∈ B ∧ ∀ x ∈ S, p ∉ ball x (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,h,large,Eventually.of_forall fun p hp => ⟨hp,by simp⟩⟩
  | @insert x T _ ih =>
    obtain ⟨K,hk,b,a⟩ := ih (fun y hy => safe y (Finset.mem_insert_of_mem hy))
    have u := safe x (Finset.mem_insert_self _ _)
    obtain ⟨L,hl,c,d⟩ := hollow m miss hk b u.1.le u.2
    refine ⟨L,hl,c,?_⟩
    filter_upwards [a,d] with p i j hp
    obtain ⟨pk,t⟩ := j hp
    obtain ⟨pb,g⟩ := i pk
    refine ⟨pb,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact t
    exact g _ e

/-- A closed protected part of positive volume may be kept as well.
Only the measure of the part outside the open set matters. -/
theorem target (m : stable V A) (h : A B) (op : IsOpen V)
    (z : volume (B \ V) < ENNReal.ofReal v) (le : v ≤ vol B) : ∃ T, A T ∧ vol T = v := by
  classical
  have hc := m.1 _ h
  have pos := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le z)
  rcases le.eq_or_lt with e|large
  · exact ⟨B,h,e.symm⟩
  by_contra miss
  obtain ⟨O,i,o,b⟩ := (B \ V).exists_isOpen_lt_of_lt (ENNReal.ofReal v) z
  have cover (x : P) (hx : x ∈ B \ O) : ∃ r, 0 < r ∧ closedBall x r ⊆ V := by
    apply nhds_basis_closedBall.mem_iff.mp
    exact op.mem_nhds (Classical.byContradiction fun n => hx.2 (i ⟨hx.1,n⟩))
  choose! f hf hsub using cover
  obtain ⟨S,a,s⟩ := (hc.inter_right o.isClosed_compl).elim_nhds_subcover
    (fun x => ball x (f x)) (fun x hx => ball_mem_nhds _ (hf x hx))
  obtain ⟨L,k,l,d⟩ := many m miss h large f S
    (fun x hx => ⟨hf _ (a _ hx),hsub _ (a _ hx)⟩)
  have inc : L ≤ᵐ[volume] O := by
    filter_upwards [d] with p j hp
    by_contra n
    obtain ⟨pB,g⟩ := j hp
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (s ⟨pB,n⟩)
    exact g x hx h
  have lt := (measure_mono_ae inc).trans_lt b
  rw [← ENNReal.toReal_lt_toReal (m.1 _ k).measure_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal pos.le] at lt
  exact l.asymm lt

/-- An open enlargement that covers B up to a null set suffices.
No regularity of B other than compact connectedness is needed. -/
theorem trim (hc : IsCompact B) (hb : IsConnected B) (hs : B ⊆ U)
    (op : IsOpen V) (uv : V ⊆ U) (full : ∀ᵐ p ∂volume, p ∈ B → p ∈ V)
    (hv : 0 ≤ v) (le : v ≤ vol B) : ∃ T, piece U T ∧ vol T = v := by
  classical
  rcases hv.eq_or_lt with e|pos
  · obtain ⟨p,hp⟩ := hb.nonempty
    exact ⟨{p},⟨isCompact_singleton,isConnected_singleton,singleton_subset_iff.mpr (hs hp)⟩,
      by simp [vol,← e]⟩
  have m : stable V (piece U) := by
    refine ⟨fun _ k => k.1,?_⟩
    intro K x r k hr sub hit
    exact ⟨compact k.1 x r,connected k.2.1 hr hit,
      sdiff_subset.trans (union_subset k.2.2 (sub.trans uv))⟩
  have z : volume (B \ V) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (full.mono fun _ h t => t.2 (h t.1))
  exact target m ⟨hc,hb,hs⟩ op (z.trans_lt (ENNReal.ofReal_pos.mpr pos)) le

#print axioms split
#print axioms compact
#print axioms inside
#print axioms outside
#print axioms cross
#print axioms connected
#print axioms same_volume
#print axioms shell
#print axioms formula
#print axioms varying
#print axioms unchanged
#print axioms less
#print axioms hollow
#print axioms many
#print axioms target
#print axioms trim

end
end OrourkeSofa.Remote.Shave
