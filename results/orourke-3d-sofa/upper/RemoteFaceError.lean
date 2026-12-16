import RemoteMaxWedge
import RemoteShellError

/-!
# Tube and volume bounds using twelve face diagonals

A missing cone needs ten times the Hausdorff error along a face
diagonal. Each side length product is charged in eight directions.
-/

namespace OrourkeSofa.Remote.FaceError

open Set Matrix MeasureTheory RayCut ShellMetric ShellError MaxWedge FaceDiagonals
noncomputable section

variable {S B C : Set P} {p q k l u : P} {r t : ℝ}

def diagonal (j : RaySum.Index) :=
  if sqDist 0 (RaySum.step j) = 2 then RaySum.step j else (0:P)

def ends (a : ℝ) (B : Set P) :=
  {p ∈ B | ∃ k, faceStep k ∧ ∀ t : ℝ, a ≤ t → p+t • k ∉ B}

set_option maxHeartbeats 1000000 in
theorem total (b : P) {a : ℝ} (ha : 0 ≤ a) :
    ∑ i : RaySum.Index, cost (a • diagonal i) b = 8*a*RaySum.sides b := by
  norm_num [RaySum.Index,Fintype.sum_prod_type,Fin.sum_univ_three,cost,diagonal,
    RaySum.step,RaySum.sign,sqDist,abs_of_nonneg ha,RaySum.sides]
  ring

theorem estimate {a : ℝ} (c : IsCompact B) (h : l ≤ u) (i : B ⊆ Icc l u) (ha : 0 ≤ a) :
    vol (ends a B) ≤ 8*a*RaySum.sides (u-l) := by
  let A := fun j => strip (Icc l u) B a (diagonal j)
  have sub : ends a B ⊆ ⋃ j, A j := by
    rintro p ⟨hp,k,b,d⟩
    obtain ⟨j,e⟩ := RaySum.covers b.1
    have eq : diagonal j = k := by simp [diagonal,e,b.2]
    apply mem_iUnion.mpr
    exact ⟨j,show p ∈ strip (Icc l u) B a (diagonal j) from eq.symm ▸ front hp (i hp) d⟩
  have w : (⋃ j, A j) ⊆ Icc l u := iUnion_subset fun _ _ z => z.1.1
  calc
    _ ≤ vol (⋃ j, A j) := measureReal_mono sub (measure_ne_top_of_subset w isCompact_Icc.measure_ne_top)
    _ ≤ ∑ j, vol (A j) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ j, cost (a • diagonal j) (u-l) := Finset.sum_le_sum fun j _ =>
      RayCut.bound h c ha (diagonal j)
    _ = _ := total _ ha

theorem error {x : P} (h : sqDist p q ≤ r^2)
    (i : sqDist (p+t • k) x ≤ r^2) (a : 0 < r) (b : 10*r ≤ t) :
    Wedges.cone k q x := by
  refine ⟨t,by linarith,?_⟩
  have f (j : Fin 3) :
      (x j-(q+t • k) j)^2 ≤ 2*(x j-(p+t • k) j)^2 + 2*(q j-p j)^2 := by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (x j-(p j+(t • k) j)+(q j-p j))]
  unfold sqDist at *
  linarith only [h,i,f 0,f 1,f 2,mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ t+10*r by linarith)]

theorem exposed (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (h : near S B r) (a : 0 < r) : band S B r ⊆ ends (10*r) S := by
  rintro x ⟨i,y,j,d⟩
  obtain ⟨k,w,o⟩ := MaxWedge.missing m c b j
  refine ⟨i,k,w,fun t u v => ?_⟩
  obtain ⟨z,hz,l⟩ := h _ v
  exact o _ hz (error d l a u)

theorem tube (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (e : IsCompact S) (h : near S B r) (a : 0 < r) (w : l ≤ u) (i : S ⊆ Icc l u) :
    vol (band S B r) ≤ 80*r*RaySum.sides (u-l) := by
  have finite := measure_ne_top_of_subset (show ends (10*r) S ⊆ S from fun _ j => j.1)
    (show volume S ≠ ⊤ from e.measure_ne_top)
  refine (measureReal_mono (exposed m c b h a) finite).trans ?_
  simpa only [← mul_assoc,show (8:ℝ)*10 = 80 by norm_num] using!
    estimate e w i (show 0 ≤ 10*r by positivity)

theorem between (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (d : near C B r) (a : 0 < r) : C \ B ⊆ ends (10*r) (B ∪ C) := by
  rintro x ⟨h,g⟩
  exact exposed m c b (either (self B r) d) a ⟨Or.inr h,border c.isClosed d h g⟩

theorem bound (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (y : maximal C) (e : IsCompact C) (f : IsConnected C)
    (d : near C B r) (j : near B C r) (a : 0 < r)
    (w : l ≤ u) (i : B ∪ C ⊆ Icc l u) :
    vol ((C \ B) ∪ (B \ C)) ≤ 80*r*RaySum.sides (u-l) := by
  have h := between y e f j a
  rw [union_comm C B] at h
  have finite := measure_ne_top_of_subset (show ends (10*r) (B ∪ C) ⊆ B ∪ C from fun _ t => t.1)
    (show volume (B ∪ C) ≠ ⊤ from (c.union e).measure_ne_top)
  refine (measureReal_mono (union_subset (between m c b d a) h) finite).trans ?_
  simpa only [← mul_assoc,show (8:ℝ)*10 = 80 by norm_num] using!
    estimate (c.union e) w i (show 0 ≤ 10*r by positivity)

theorem volume_error (m : maximal B) (c : IsCompact B) (b : IsConnected B)
    (y : maximal C) (e : IsCompact C) (f : IsConnected C)
    (d : near C B r) (j : near B C r) (a : 0 < r)
    (w : l ≤ u) (i : B ∪ C ⊆ Icc l u) :
    |vol B - vol C| ≤ 80*r*RaySum.sides (u-l) := by
  have p := bound m c b y e f d j a w i
  have q := loss e c
  rw [union_comm] at q
  exact abs_sub_le_iff.mpr ⟨q.trans p,(loss c e).trans p⟩

#print axioms total
#print axioms estimate
#print axioms error
#print axioms exposed
#print axioms tube
#print axioms between
#print axioms bound
#print axioms volume_error

end
end OrourkeSofa.Remote.FaceError
