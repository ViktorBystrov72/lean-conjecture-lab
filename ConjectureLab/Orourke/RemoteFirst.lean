module

public import ConjectureLab.Orourke.RemoteLine

/-!
# A proof of the initial coefficient without enumeration

The first arc turns the axis from +x to +y. The second turns it from
+y to +z. They are given by linear paths in signed quaternion space.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set RemoteGraph

noncomputable section

namespace First

def arcL (t : ℝ) : Q := ![1,0,0,t]
def arcU (t : ℝ) : Q := ![1,t,-t,1]

def firstTrace := (arcL '' Icc (0:ℝ) 1) ∪ (arcU '' Icc (0:ℝ) 1)

lemma trace_preconnected : IsPreconnected firstTrace := by
  have hl : Continuous arcL := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [arcL] <;> fun_prop
  have hu : Continuous arcU := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [arcU] <;> fun_prop
  have he : arcU 0 = arcL 1 := by simp [arcL,arcU]
  exact IsPreconnected.union' ⟨arcL 1,⟨1,right_mem_Icc.mpr zero_le_one,rfl⟩,
    ⟨0,left_mem_Icc.mpr zero_le_one,he⟩⟩ (isPreconnected_Icc.image _ hl.continuousOn)
    (isPreconnected_Icc.image _ hu.continuousOn)

variable {t : ℝ}

lemma arcL_face (h : t ∈ Icc (0:ℝ) 1) : arcL t ∈ face := by
  refine ⟨?_,0,by simp [arcL]⟩
  intro k
  fin_cases k <;> simp [arcL,abs_of_nonneg h.1,h.2]

lemma arcU_face (h : t ∈ Icc (0:ℝ) 1) : arcU t ∈ face := by
  refine ⟨?_,0,by simp [arcU]⟩
  intro k
  fin_cases k <;> simp [arcU,abs_of_nonneg h.1,h.2]

lemma arcL_signs (h : t ∈ Icc (0:ℝ) 1) :
    0 ≤ column (arcL t) 0 ∧ 0 ≤ column (arcL t) 1 ∧ column (arcL t) 2 = 0 := by
  have ha : 0 ≤ 1 - t^2 := by nlinarith [h.1,h.2]
  have hh : 0 ≤ t := h.1
  rw [column,rotation_matrix (arcL_face h)]
  simp [matrixAction,arcL,basisX]
  constructor
  · exact mul_nonneg (by positivity) ha
  · positivity

lemma arcU_signs (h : t ∈ Icc (0:ℝ) 1) :
    column (arcU t) 0 = 0 ∧ 0 ≤ column (arcU t) 1 ∧ 0 ≤ column (arcU t) 2 := by
  have ha : 0 ≤ 1 - t^2 := by nlinarith [h.1,h.2]
  have hh : 0 ≤ t := h.1
  rw [column,rotation_matrix (arcU_face h)]
  simp [matrixAction,arcU,basisX]
  constructor
  · apply mul_nonneg (by positivity)
    nlinarith
  · positivity

lemma arcU_end : column (arcU 1) 1 = 0 := by
  rw [column,rotation_matrix (arcU_face (right_mem_Icc.mpr zero_le_one))]
  norm_num [matrixAction,arcU,basisX]

abbrev rowNodes := Node (material (n:=1) (by decide)) (orientations (by decide)) Row
abbrev rowPatch (v : rowNodes) := facetCell v.val.2

lemma trace_covered (q : Q) (hq : q ∈ firstTrace) : ∃ v : rowNodes, q ∈ rowPatch v := by
  rcases hq with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · obtain ⟨j,hj⟩ := facet_cover (n:=1) (by decide) _ (arcL_face ht)
    obtain ⟨x,y,z⟩ := arcL_signs ht
    exact ⟨⟨(false,j),row_lower hj x y z⟩,hj⟩
  · obtain ⟨j,hj⟩ := facet_cover (n:=1) (by decide) _ (arcU_face ht)
    obtain ⟨x,y,z⟩ := arcU_signs ht
    exact ⟨⟨(true,j),row_upper hj x y z⟩,hj⟩

lemma full_row : accepted (n:=1) (by decide) Row := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨i,hi⟩ := facet_cover (n:=1) (by decide) _ (arcL_face h₀)
  obtain ⟨j,hj⟩ := facet_cover (n:=1) (by decide) _ (arcU_face h₁)
  obtain ⟨x,y,z⟩ := arcL_signs h₀
  obtain ⟨u,v,w⟩ := arcU_signs h₁
  let a : rowNodes := ⟨(false,i),row_lower hi x y z⟩
  let b : rowNodes := ⟨(true,j),row_upper hj u v w⟩
  refine ⟨all_linked _,a,b,rfl,hi,rfl,small hj 1 arcU_end,?_⟩
  exact walk_of_cover rowPatch (fun _ => isClosed_Icc) trace_preconnected trace_covered
    (a:=a) (b:=b) ⟨_,Or.inl ⟨0,h₀,rfl⟩,hi⟩ ⟨_,Or.inr ⟨1,h₁,rfl⟩,hj⟩

end First

theorem first_count : countAt (n:=1) (by decide) = 6 := by
  refine le_antisymm (by simpa using count_le (n:=1) (by decide)) ?_
  have h := le_best _ _ First.full_row
  rw [First.Row,ncard_univ,index_card] at h
  exact h

end
end OrourkeSofa.Remote
