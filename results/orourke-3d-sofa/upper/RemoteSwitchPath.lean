import RemoteClosedTransfer
import RemoteHalfTurns

/-!
# Crossing between two closed slabs at discrete switch rotations

A passage may switch infinitely often. We only need that near each
time the rotations of all switches are equal to the current rotation.
The stronger relation used below also allows locally linked switches.
-/

namespace OrourkeSofa.Remote.SwitchPath

open Set Matrix Filter Topology ClosedTransfer PoseLift
noncomputable section

variable {R : ℝ → ℝ → Prop} {A B : Set ℝ}

/-- Connect y to x directly in one piece, or via a switch within
the same small time interval. -/
theorem reach (trans : ∀ u v w, R u v → R v w → R u w)
    (a : IsClosed A) (b : IsClosed B) (cov : ∀ t, t ∈ A ∨ t ∈ B)
    (step : ∀ T ⊆ A, IsPreconnected T → ∀ i ∈ T, ∀ j ∈ T, R i j)
    {I : Set ℝ} (c : IsCompact I) (conn : IsPreconnected I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (ha : y ∈ A)
    (link : ∀ t ∈ I, t ∈ A → t ∈ B → R x t) : R x y := by
  by_cases h : (I ∩ B).Nonempty
  · have eq : (I ∩ A) ∪ (I ∩ B) = I := by
      rw [← inter_union_distrib_left]
      exact inter_eq_left.mpr (fun t _ => cov t)
    obtain ⟨T,sub,_,k,m,z,hz,_,nz⟩ := HalfTurns.cut (c.inter_right a)
      (c.isClosed.inter b) (eq.symm ▸ conn) ⟨hy,ha⟩ h
    exact trans x z y (link z (sub hz).1 (sub hz).2 nz)
      (step T (sub.trans inter_subset_right) k.2 z hz y m)
  · exact step I (fun t ht => (cov t).resolve_right (fun j => h ⟨t,ht,j⟩)) conn x hx y hy

theorem two_closed (trans : ∀ u v w, R u v → R v w → R u w)
    (symm : ∀ u v, R u v → R v u)
    (a : IsClosed A) (b : IsClosed B) (cov : ∀ t, t ∈ A ∨ t ∈ B)
    (first : ∀ T ⊆ A, IsPreconnected T → ∀ i ∈ T, ∀ j ∈ T, R i j)
    (last : ∀ T ⊆ B, IsPreconnected T → ∀ i ∈ T, ∀ j ∈ T, R i j)
    (link : ∀ x, ∀ᶠ t in 𝓝 x, t ∈ A → t ∈ B → R x t) (x y : ℝ) : R x y := by
  refine (isPreconnected_univ (α:=ℝ)).induction₂ R ?_
    (fun i j k _ _ _ => trans i j k) (fun i j _ _ => symm i j) (mem_univ x) (mem_univ y)
  intro i _
  rw [nhdsWithin_univ]
  obtain ⟨l,r,hi,s,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (link i)
  filter_upwards [s] with j hj
  rcases cov j with h|h
  · exact reach trans a b cov first isCompact_Icc isPreconnected_Icc hi hj h (fun _ t => sub t)
  · exact reach trans b a (fun t => (cov t).symm) last isCompact_Icc isPreconnected_Icc hi hj h
      (fun _ t p q => sub t q p)

theorem segment {T : Set ℝ} (conn : IsPreconnected T) {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T) :
    JoinedIn T u v := by
  have direct {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) (h : x ≤ y) : JoinedIn T x y := by
    have c : Continuous (fun s : ℝ => (1-s)*x+s*y) := by fun_prop
    refine JoinedIn.ofLine c.continuousOn (by simp) (by simp) ?_
    rintro _ ⟨s,hs,rfl⟩
    exact conn.Icc_subset hx hy (between hs h)
  rcases le_total u v with e|e
  · exact direct hu hv e
  · exact (direct hv hu e).symm

variable {M N : ℝ} {K : Set P} {g t : MatrixPose}

theorem by_shift (hn : 0 < N) (hc : IsCompact K) (hb : K.Nonempty)
    {f : ℝ → MatrixPose} (cf : Continuous f) {s : ℝ} {T : Set ℝ}
    (leg : ∀ i ∈ T, raise (f i,s) ∈ legal N K) (conn : IsPreconnected T)
    {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T) : linked N K (f u).1 (f v).1 := by
  have path : JoinedIn (legal N K) (raise (f u,s)) (raise (f v,s)) := by
    refine ((segment conn hu hv).map
      (raise_cont.comp (cf.prodMk continuous_const)).continuousOn).mono ?_
    rintro _ ⟨i,hi,rfl⟩
    exact leg i hi
  intro a b j l
  exact (same hn hc hb (f u).1 _ _ j path.source_mem).trans
    (path.trans (same hn hc hb (f v).1 _ _ path.target_mem l))

def isolated (M : ℝ) (K : Set P) : Prop :=
  ∀ g ∈ legal M K, ∀ᶠ t in 𝓝 g, t ∈ legal M K → t ∈ lower K → t ∈ upper K → t.1 = g.1

theorem follow (hm : 0 < M) (long : M ≤ N) (hc : IsCompact K) (hb : K.Nonempty)
    {f : ℝ → MatrixPose} (cf : Continuous f) (leg : ∀ i, f i ∈ legal M K)
    (cov : ∀ i, f i ∈ lower K ∨ f i ∈ upper K)
    (switch : ∀ i, ∀ᶠ j in 𝓝 i, f j ∈ lower K → f j ∈ upper K → (f j).1 = (f i).1)
    (x y : ℝ) : linked N K (f x).1 (f y).1 := by
  have hn := hm.trans_le long
  have d := sub_nonneg.mpr long
  have lo (i) (h : f i ∈ lower K) : raise (f i,0) ∈ legal N K :=
    correct hm long (leg i) ⟨le_rfl,d⟩ (Or.inl h) (Or.inr rfl)
  have up (i) (h : f i ∈ upper K) : raise (f i,N-M) ∈ legal N K :=
    correct hm long (leg i) ⟨d,le_rfl⟩ (Or.inr rfl) (Or.inl h)
  have fe (i) : (f i).1 ∈ feasible N K := by
    rcases cov i with h|h
    · exact ⟨_,lo i h⟩
    · exact ⟨_,up i h⟩
  refine two_closed (R:=fun i j => linked N K (f i).1 (f j).1)
    (fun _ j _ p q => PoseLift.trans p q (fe j)) (fun _ _ p => PoseLift.symm p)
    ((lower_closed K).preimage cf) ((upper_closed K).preimage cf) cov ?_ ?_ ?_ x y
  · exact fun _ h k _ i _ j => by_shift hn hc hb cf (fun t a => lo t (h a)) k i j
  · exact fun _ h k _ i _ j => by_shift hn hc hb cf (fun t a => up t (h a)) k i j
  · intro i
    filter_upwards [switch i] with j hj
    intro a b
    rw [hj a b]
    exact same hn hc hb _

theorem lengthen_path (hm : 0 < M) (long : M ≤ N) (hc : IsCompact K) (hb : K.Nonempty)
    (iso : isolated M K) (en : enters K g) (ex : exits M K t) (path : JoinedIn (legal M K) g t)
    (cov : ∀ i, path.somePath i ∈ lower K ∨ path.somePath i ∈ upper K) : travels N K := by
  let f := path.somePath.extend
  have hit (x : ℝ) : ∃ i, path.somePath i = f x := by
    have h : f x ∈ range path.somePath.extend := mem_range_self _
    rwa [Path.extend_range] at h
  have leg (x : ℝ) : f x ∈ legal M K := by
    obtain ⟨i,e⟩ := hit x
    exact e ▸ path.somePath_mem i
  have cut (x : ℝ) : f x ∈ lower K ∨ f x ∈ upper K := by
    obtain ⟨i,e⟩ := hit x
    rw [← e]
    exact cov i
  have h := follow hm long hc hb f.continuous leg cut (fun i => by
    filter_upwards [(f.continuous.tendsto i).eventually (iso _ (leg i))] with j hj
    exact hj (leg j)) 0 1
  change linked N K (path.somePath.extend 0).1 (path.somePath.extend 1).1 at h
  rw [Path.extend_zero,Path.extend_one] at h
  have exit := raise_exit N ex
  refine ⟨g,_,en,exit,h g.2 (raise (t,N-M)).2 ?_ ?_⟩
  · exact ⟨path.source_mem.1,fun p hp => Or.inl (en p hp)⟩
  · exact ⟨path.target_mem.1,fun p hp => Or.inr (Or.inr (exit p hp))⟩

#print axioms reach
#print axioms two_closed
#print axioms segment
#print axioms by_shift
#print axioms follow
#print axioms lengthen_path

end
end OrourkeSofa.Remote.SwitchPath
