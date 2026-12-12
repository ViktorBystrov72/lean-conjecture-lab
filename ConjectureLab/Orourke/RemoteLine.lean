module

public import ConjectureLab.Orourke.RemoteMatrix
public import ConjectureLab.Orourke.RemoteRefinement

/-!
# The initial row of six sites

This file shows that the full row passes the relaxed tests at all
cells touching two explicit rotation arcs. It uses no computation on
the quaternion lattice.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGrid

noncomputable section

lemma all_linked {n : ℕ} (hn : 0 < n) : (material hn).linked univ := by
  have eq : (material hn).occupied box = univ := by
    apply eq_univ_of_forall
    intro i
    exact ⟨_,cube_inside hn i (cube_marked i),cube_marked i⟩
  have box_eq : box = Icc (0 : P) (fun k => (side k : ℝ)) := by
    ext p
    rw [in_box]
    exact ⟨fun h => ⟨fun k => (h k).1,fun k => (h k).2⟩,fun h k => ⟨h.1 k,h.2 k⟩⟩
  have hc : IsConnected box := by
    rw [box_eq]
    exact (convex_Icc _ _).isConnected ⟨0,le_rfl,fun _ => Nat.cast_nonneg _⟩
  rw [← eq]
  exact (material hn).occupied_linked Subset.rfl hc

lemma rot_diff {q : Q} (hq : q ∈ face) (x y : P) :
    rot q x - rot q y = rot q (x-y) := by
  have he : pureVec (x-y) = pureVec x - pureVec y := by ext <;> simp [pureVec]
  rw [rot_sub hq,rot_face hq,he]

namespace First

abbrev Row := (univ : Set (Index 1))
abbrev points := (material (n:=1) (by decide)).sites Row

def station (i : Row) : ℝ := (i.val 0).val

lemma station_mem (i : Row) : 0 ≤ station i ∧ station i ≤ 5 :=
  ⟨Nat.cast_nonneg _, by
    have h : (i.val 0).val < 6 := (i.val 0).isLt
    unfold station
    exact_mod_cast Nat.le_of_lt_succ h⟩

lemma point_sub (i j : Row) : points i - points j = (station i - station j) • basisX := by
  have y : i.val 1 = j.val 1 := @Subsingleton.elim (Fin 1) _ (i.val 1) (j.val 1)
  have z : i.val 2 = j.val 2 := @Subsingleton.elim (Fin 1) _ (i.val 2) (j.val 2)
  change siteAt i.val - siteAt j.val = _
  funext k
  fin_cases k <;> simp [siteAt,middle,station,basisX,y,z]

lemma row_sub {q : Q} (hq : q ∈ face) (k : Fin 3) (i j : Row) :
    rot q (points i) k - rot q (points j) k = (station i - station j) * column q k := by
  rw [← Pi.sub_apply,rot_diff hq,point_sub,rot_smul]
  rfl

lemma near_column {q : Q} {j : Facet 1} (hq : q ∈ facetCell j) (k : Fin 3) :
    column q k - 1/10 ≤ column (facetCenter j) k ∧
    column (facetCenter j) k ≤ column q k + 1/10 := by
  have h := facet_inside (n:=1) (by decide) j hq
  have h' := facet_inside (n:=1) (by decide) j (facet_marked j)
  have hd : ‖quat q - quat (facetCenter j)‖ ≤ Real.sqrt 3 / 80 := by
    simpa [step] using facet_radius j q hq
  constructor
  · linarith [column_error h h' hd k]
  · linarith [column_error h' h (by rw [norm_sub_rev]; exact hd) k]

lemma small {q : Q} {j : Facet 1} (hq : q ∈ facetCell j) (k : Fin 3) (hz : column q k = 0) :
    Slab (tol 1) (fun i => rot (facetCenter j) (points i) k) := by
  have hr := facet_inside (n:=1) (by decide) j (facet_marked j)
  obtain ⟨lo,hi⟩ := near_column hq k
  intro i u
  rw [row_sub hr]
  obtain ⟨a,b⟩ := station_mem i
  obtain ⟨c,d⟩ := station_mem u
  have h₁ : |station i - station u| ≤ 5 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |column (facetCenter j) k| ≤ 1/10 := abs_le.mpr ⟨by linarith,by linarith⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans (by norm_num [tol,step])

lemma half_pair {q : Q} {j : Facet 1} (hq : q ∈ facetCell j) (k : Fin 3)
    (hz : 0 ≤ column q k) (i u : Row) (hd : station i - station u ≤ 5/2) :
    rot (facetCenter j) (points i) k - rot (facetCenter j) (points u) k ≤ tol 1 := by
  have hr := facet_inside (n:=1) (by decide) j (facet_marked j)
  have lo : -(1/10) ≤ column (facetCenter j) k := by linarith [(near_column hq k).1]
  have hi := column_bound hr k
  rw [row_sub hr]
  have e : tol 1 = 3 := by norm_num [tol,step]
  rw [e]
  rcases le_total 0 (station i - station u) with h|h
  · exact (mul_le_of_le_one_right h hi).trans (by linarith)
  · have hl : -(5 : ℝ) ≤ station i - station u := by
      linarith [(station_mem i).1,(station_mem u).2]
    linarith [mul_le_mul_of_nonpos_left lo h]

lemma row_lower {q : Q} {j : Facet 1} (hq : q ∈ facetCell j)
    (hx : 0 ≤ column q 0) (hy : 0 ≤ column q 1) (hz : column q 2 = 0) :
    accepts false (tol 1) (facetCenter j) points := by
  change Lower _ _ _ _
  refine ⟨small hq 2 hz,?_⟩
  intro i a b
  rcases le_total (station i) (5/2) with h|h
  · exact Or.inr (half_pair hq 1 hy i b (by linarith [(station_mem b).1]))
  · exact Or.inl (half_pair hq 0 hx a i (by linarith [(station_mem a).2]))

lemma row_upper {q : Q} {j : Facet 1} (hq : q ∈ facetCell j)
    (hx : column q 0 = 0) (hy : 0 ≤ column q 1) (hz : 0 ≤ column q 2) :
    accepts true (tol 1) (facetCenter j) points := by
  change Upper _ _ _ _
  refine ⟨small hq 0 hx,?_⟩
  intro i a b
  rcases le_total (station i) (5/2) with h|h
  · exact Or.inl (half_pair hq 2 hz i a (by linarith [(station_mem a).1]))
  · exact Or.inr (half_pair hq 1 hy b i (by linarith [(station_mem b).2]))

end First
end
end OrourkeSofa.Remote
