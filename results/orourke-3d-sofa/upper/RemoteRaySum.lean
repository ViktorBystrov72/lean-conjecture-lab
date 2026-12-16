import RemoteRayCut

/-!
# A quantitative bound from 26 directional tests

Sum the exposed box faces once in each signed direction.
The zero direction has zero cost and simplifies the indexing.
-/

namespace OrourkeSofa.Remote.RaySum

open Set Matrix MeasureTheory RayCut Octants
noncomputable section

abbrev Index := Fin 3 × Fin 3 × Fin 3
def sign : Fin 3 → ℝ := ![-1,0,1]
def step (i : Index) : P := ![sign i.1, sign i.2.1, sign i.2.2]

def sides (b : P) := b 1*b 2 + b 0*b 2 + b 0*b 1

theorem letters {x : ℝ} (a : x = 0 ∨ |x| = 1) : ∃ i, sign i = x := by
  rcases a with e|e
  · exact ⟨1,e.symm⟩
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at e
    exact ⟨2,e.symm⟩
  · rw [abs_of_nonpos h] at e
    exact ⟨0,show (-1:ℝ) = x by linarith⟩

theorem covers {k : P} (h : direction k) : ∃ i, step i = k := by
  obtain ⟨x,a⟩ := letters (h.2 0)
  obtain ⟨y,b⟩ := letters (h.2 1)
  obtain ⟨z,c⟩ := letters (h.2 2)
  refine ⟨(x,y,z),?_⟩
  ext i
  fin_cases i <;> simp [step,a,b,c]

set_option maxHeartbeats 800000 in
theorem total (b : P) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i : Index, cost (a • step i) b = 18*a*sides b := by
  simp [Index,Fintype.sum_prod_type,Fin.sum_univ_three,cost,step,sign,abs_of_nonneg ha,sides]
  ring

def ends (a : ℝ) (B : Set P) :=
  {p ∈ B | ∃ k, direction k ∧ ∀ t : ℝ, a ≤ t → p+t • k ∉ B}

theorem estimate {B : Set P} {l u : P} {a : ℝ}
    (c : IsCompact B) (h : l ≤ u) (i : B ⊆ Icc l u) (ha : 0 ≤ a) :
    vol (ends a B) ≤ 18*a*sides (u-l) := by
  let W := fun j => strip (Icc l u) B a (step j)
  have sub : ends a B ⊆ ⋃ j, W j := by
    rintro p ⟨hp,k,b,d⟩
    obtain ⟨j,rfl⟩ := covers b
    exact mem_iUnion.mpr ⟨j,front hp (i hp) d⟩
  have w : (⋃ j, W j) ⊆ Icc l u := iUnion_subset fun _ _ a => a.1.1
  calc
    _ ≤ vol (⋃ j, W j) :=
      measureReal_mono sub (measure_ne_top_of_subset w isCompact_Icc.measure_ne_top)
    _ ≤ ∑ j, vol (W j) := measureReal_iUnion_fintype_le W
    _ ≤ ∑ j, cost (a • step j) (u-l) := Finset.sum_le_sum fun j _ => bound h c ha (step j)
    _ = _ := total _ ha

#print axioms letters
#print axioms covers
#print axioms total
#print axioms estimate

end
end OrourkeSofa.Remote.RaySum
