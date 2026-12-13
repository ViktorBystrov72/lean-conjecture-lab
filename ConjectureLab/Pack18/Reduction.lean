module

public import ConjectureLab.Pack18.OrbitData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The geometry of the 187 canonical classes implies the exact optimum. -/
@[expose] public section
namespace ConjectureLab.Pack18
open ConjectureLab.PackingEndpoint

/-- Every packing of a side at most U supplies a scene in the finite inventory. -/
theorem canonical {L : ℝ} {q : Fin 18 → Tile} (small : L ≤ U) (pack : Centered L q) :
    ∃ (i : ClassId) (p : Mark → Pose), Scene L (holes i) p := by
  obtain ⟨a,b,c,p,ab,bc,h⟩ := exists_triple small pack
  have key := h.transport (route a b c).2
  rw [routes_checked a b c ab bc] at key
  exact ⟨_,_,key⟩

def Excluded (i : ClassId) : Prop :=
  ∀ (L : ℝ) (p : Mark → Pose), 4 < L → L < H → Scene L (holes i) p → False

/-- The fixed maximizing direction at equality works for every larger side too. -/
theorem support_of_endpoint {L : ℝ} (hL : H ≤ L) :
    ∃ w : Vec, dot w w = 1 ∧ 2 ≤ (L-3)*w.1 + (L-4)*w.2 := by
  have root := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have eq : (H-3)^2+(H-4)^2 = 4 := by
    unfold H
    linear_combination root / 2
  have hh := window.1
  refine ⟨((H-3)/2,(H-4)/2),?_,?_⟩
  · dsimp only [dot]
    linear_combination eq / 4
  · dsimp
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hL)
      (show 0 ≤ 2*H-7 by linarith only [hh])]

/-- The remaining exclusions are statements about real poses in named scenes. -/
theorem centered_of_exclusions (excluded : ∀ i, Excluded i) : CenteredSupport := by
  intro L q large small pack
  have lower : H ≤ L := by
    by_contra! improvement
    obtain ⟨i,p,h⟩ := canonical small pack
    exact excluded i L p large improvement h
  obtain ⟨w,unit,hs⟩ := support_of_endpoint lower
  exact ⟨w,unit,Or.inl hs⟩

theorem minimum_of_exclusions (excluded : ∀ i, Excluded i) :
    IsLeast {L : ℝ | ∃ p : Fin 18 → Tile, isPacking L p} H :=
  minimum_of_centered_support (centered_of_exclusions excluded)

end ConjectureLab.Pack18
