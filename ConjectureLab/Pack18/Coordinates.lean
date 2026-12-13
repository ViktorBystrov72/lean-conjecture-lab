module

public import ConjectureLab.Pack18.Models
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A formulation using just the coordinates of rotated points

Here local coordinates range from -1/2 to 1/2 in actual units.
The second condition prohibits coincidence only for strictly interior points.
-/
@[expose] public section
namespace ConjectureLab.Pack18

noncomputable def place (x y θ u v : ℝ) : ℝ × ℝ :=
  (x + u * Real.cos θ - v * Real.sin θ, y + u * Real.sin θ + v * Real.cos θ)

def Admissible (L : ℝ) (x y θ : Fin 18 → ℝ) : Prop :=
  (∀ i u v, |u| ≤ (1:ℝ)/2 → |v| ≤ (1:ℝ)/2 →
    (place (x i) (y i) (θ i) u v).1 ∈ Set.Icc 0 L ∧
    (place (x i) (y i) (θ i) u v).2 ∈ Set.Icc 0 L) ∧
  (∀ i j, i ≠ j → ∀ u v a b, |u| < (1:ℝ)/2 → |v| < (1:ℝ)/2 →
    |a| < (1:ℝ)/2 → |b| < (1:ℝ)/2 →
    place (x i) (y i) (θ i) u v ≠ place (x j) (y j) (θ j) a b)

private theorem scale (x y θ u v : ℝ) :
    point (rotatedTile x y θ) (2*u) (2*v) = place x y θ u v := by
  ext <;> simp only [point, rotatedTile, place] <;> ring

private theorem unscale (x y θ u v : ℝ) :
    place x y θ (u/2) (v/2) = point (rotatedTile x y θ) u v := by
  rw [← scale, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem double_le {u : ℝ} (h : |u| ≤ 1/2) : |2*u| ≤ 1 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private theorem double_lt {u : ℝ} (h : |u| < 1/2) : |2*u| < 1 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private theorem half_le {u : ℝ} (h : |u| ≤ 1) : |u/2| ≤ 1/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private theorem half_lt {u : ℝ} (h : |u| < 1) : |u/2| < 1/2 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem admissible_iff (L : ℝ) (x y θ : Fin 18 → ℝ) :
    Admissible L x y θ ↔ isPacking L (fun i => rotatedTile (x i) (y i) (θ i)) := by
  constructor
  · rintro ⟨walls,apart⟩
    refine ⟨fun _ => rotated_unit _ _ _,?_,?_⟩
    · intro i u v hu hv
      simpa only [unscale] using walls i _ _ (half_le hu) (half_le hv)
    · intro i j ne
      apply Set.disjoint_left.mpr
      rintro z ⟨u,v,hu,hv,rfl⟩ ⟨a,b,ha,hb,e⟩
      apply apart i j ne _ _ _ _ (half_lt hu) (half_lt hv) (half_lt ha) (half_lt hb)
      simpa only [unscale] using e.symm
  · rintro ⟨_,walls,apart⟩
    constructor
    · intro i u v hu hv
      simpa only [scale] using walls i _ _ (double_le hu) (double_le hv)
    · intro i j ne u v a b hu hv ha hb eq
      apply Set.disjoint_left.mp (apart i j ne)
        (show place (x i) (y i) (θ i) u v ∈ interior (rotatedTile (x i) (y i) (θ i)) from
          ⟨_,_,double_lt hu,double_lt hv,scale _ _ _ _ _⟩)
      exact ⟨_,_,double_lt ha,double_lt hb,(scale _ _ _ _ _).trans eq.symm⟩

theorem exists_admissible_iff (L : ℝ) :
    (∃ x y θ : Fin 18 → ℝ, Admissible L x y θ) ↔ FitsAngles L := by
  simp only [FitsAngles, admissible_iff]

end ConjectureLab.Pack18
