import RemoteClassMax

/-!
# Exterior access to every point on a saturated boundary

A missing open octant gives an exterior ray. Join any two boundary
points through one large sphere, without entering the interior.
-/

namespace OrourkeSofa.Remote.Exterior

open Set Matrix Metric SafeCore Saturation
noncomputable section

variable {B : Set P} {x y : P}

theorem escape (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hx : x ∈ frontier B) : ∃ d : P, d ≠ 0 ∧ ∀ t : ℝ, 0 < t → x + t • d ∉ B := by
  obtain ⟨A,h,b⟩ := octant s c k hx
  let d := Aᵀ *ᵥ ![1,-1,1]
  have up : below 0 (A *ᵥ d) := by simp [d,mulVec_mulVec,right_rot h,below]
  have ne : d ≠ 0 := fun e => by simp [e,below] at up
  by_cases r : ∃ t : ℝ, 0 < t ∧ x+t • d ∈ B
  · obtain ⟨t,u,v⟩ := r
    exact ⟨-d,neg_ne_zero.mpr ne,fun _ a i =>
      b ⟨_,i,_,v,(advanced up a).2,(advanced up u).1⟩⟩
  exact ⟨d,ne,fun _ a i => r ⟨_,a,i⟩⟩

theorem meets_sphere {r : ℝ} (b : ‖x‖ < r) {d : P} (hd : d ≠ 0)
    (hx : x ∈ frontier B) (out : ∀ t : ℝ, 0 < t → x+t • d ∉ B) :
    ∃ S, IsPreconnected S ∧ S ⊆ (interior B)ᶜ ∧ x ∈ S ∧ (S ∩ sphere (0:P) r).Nonempty := by
  let f := fun t : ℝ => x+t • d
  have cf : Continuous f := by unfold f; fun_prop
  have a : 0 < ‖d‖ := norm_pos_iff.mpr hd
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((r+‖x‖)/‖d‖))
  have p : 0 < u := (le_max_left _ _).trans_lt hu
  have far : r ≤ ‖f u‖ := by
    have z := (div_lt_iff₀ a).mp ((le_max_right _ _).trans_lt hu)
    have i := norm_sub_le (f u) x
    rw [show f u-x = u • d by unfold f; abel,norm_smul,Real.norm_eq_abs,abs_of_pos p] at i
    linarith
  have atZero : f 0 = x := by simp [f]
  obtain ⟨t,ht,eq⟩ := (isPreconnected_Ici (a:=(0:ℝ))).intermediate_value
    (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr p.le) cf.norm.continuousOn (show r ∈ Icc ‖f 0‖ ‖f u‖ from
      ⟨by rw [atZero]; exact b.le,far⟩)
  refine ⟨f '' Ici 0,isPreconnected_Ici.image _ cf.continuousOn,?_,⟨0,Set.mem_Ici.mpr le_rfl,atZero⟩,
    f t,⟨t,ht,rfl⟩,by simpa [mem_sphere] using eq⟩
  rintro _ ⟨t,ht,rfl⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from ht) with e|e
  · subst t
    rw [atZero]
    exact hx.2
  exact fun i => out t e (interior_subset i)

theorem exterior (s : saturated B) (c : IsCompact B) (k : IsConnected B)
    (hx : x ∈ frontier B) (hy : y ∈ frontier B) :
    ∃ S, IsPreconnected S ∧ S ⊆ (interior B)ᶜ ∧ x ∈ S ∧ y ∈ S := by
  obtain ⟨L,b⟩ := c.exists_bound_of_continuousOn continuous_id.continuousOn
  have i : frontier B ⊆ B := frontier_subset_closure.trans_eq c.isClosed.closure_eq
  have h (p : P) (hp : p ∈ B) : ‖p‖ < L+1 := (b p hp).trans_lt (lt_add_one _)
  have cl : sphere (0:P) (L+1) ⊆ (interior B)ᶜ := by
    intro p hp e
    exact (h p (interior_subset e)).ne (by simpa [mem_sphere] using hp)
  have conn := isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [P])
    (0:P) (L+1)
  obtain ⟨u,a,d⟩ := escape s c k hx
  obtain ⟨v,g,l⟩ := escape s c k hy
  obtain ⟨U,p,f,j,m⟩ := meets_sphere (h x (i hx)) a hx d
  obtain ⟨V,q,t,r,w⟩ := meets_sphere (h y (i hy)) g hy l
  have left := IsPreconnected.union' m p conn
  have meet : (V ∩ (U ∪ sphere (0:P) (L+1))).Nonempty :=
    w.mono (inter_subset_inter_right V subset_union_right)
  exact ⟨_,IsPreconnected.union' meet q left,union_subset t (union_subset f cl),
    Or.inr (Or.inl j),Or.inl r⟩

theorem nonempty (c : IsCompact B) (k : IsConnected B) : (frontier B).Nonempty := by
  obtain ⟨p,hp⟩ := k.nonempty
  by_cases u : p ∈ interior B
  · obtain ⟨_,_,h⟩ := PoseClass.ray_hit c u (show (1:P) ≠ 0 from one_ne_zero)
    exact ⟨_,h⟩
  exact ⟨p,subset_closure hp,u⟩

#print axioms escape
#print axioms meets_sphere
#print axioms exterior
#print axioms nonempty

end
end OrourkeSofa.Remote.Exterior
