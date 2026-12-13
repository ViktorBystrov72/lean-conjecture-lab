module

public import ConjectureLab.Pack18.Minimum
public import ConjectureLab.SquarePacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith

/-!
# Two equivalent descriptions of a freely rotated unit square

A directed side is a real unit vector. The angle version uses an arbitrary
real angle for every tile. Both tests of containment include the boundary.
Only the open interiors must be disjoint.
-/
@[expose] public section
namespace ConjectureLab.Pack18

noncomputable def rotatedTile (x y θ : ℝ) : Tile := ⟨x,y,Real.cos θ,Real.sin θ⟩

theorem rotated_unit (x y θ : ℝ) :
    (rotatedTile x y θ).c^2 + (rotatedTile x y θ).s^2 = 1 := Real.cos_sq_add_sin_sq θ

theorem orientation {c s : ℝ} (unit : c^2+s^2=1) :
    ∃ θ, Real.cos θ=c ∧ Real.sin θ=s := by
  have l : -1 ≤ c := by nlinarith [sq_nonneg s]
  have h : c ≤ 1 := by nlinarith [sq_nonneg s]
  have co := Real.cos_arccos l h
  have si : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos,show 1-c^2=s^2 by linarith only [unit],Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with pos | neg
  · exact ⟨Real.arccos c,co,si.trans (abs_of_nonneg pos)⟩
  · exact ⟨-Real.arccos c,by rw [Real.cos_neg,co],by rw [Real.sin_neg,si,abs_of_nonpos neg,neg_neg]⟩

def FitsAngles (L : ℝ) : Prop :=
  ∃ x y θ : Fin 18 → ℝ, isPacking L (fun i => rotatedTile (x i) (y i) (θ i))

theorem fits_angles_iff (L : ℝ) : FitsAngles L ↔ ∃ p : Fin 18 → Tile, isPacking L p := by
  constructor
  · rintro ⟨x,y,θ,h⟩
    exact ⟨_,h⟩
  · rintro ⟨p,ok⟩
    have repr (i : Fin 18) : ∃ θ, rotatedTile (p i).x (p i).y θ = p i := by
      obtain ⟨θ,co,si⟩ := orientation (ok.1 i)
      exact ⟨θ,by rw [rotatedTile,co,si]⟩
    choose θ h using repr
    refine ⟨fun i => (p i).x,fun i => (p i).y,θ,?_⟩
    simpa only [h] using ok

theorem isPacking.enlarge {p : Fin 18 → Tile} {L M : ℝ} (h : isPacking L p) (inc : L ≤ M) :
    isPacking M p := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i u v a b
  obtain ⟨⟨x,X⟩,⟨y,Y⟩⟩ := h.2.1 i u v a b
  exact ⟨⟨x,X.trans inc⟩,⟨y,Y.trans inc⟩⟩

noncomputable def realTile (q : SquarePacking.Placement) : Tile := ⟨q.x,q.y,q.c,q.s⟩

theorem rational_packing {L : ℝ} {q : Fin 18 → SquarePacking.Placement}
    (h : SquarePacking.IsPacking L q) : isPacking L (realTile ∘ q) := by
  refine ⟨h.1,?_,h.2.2⟩
  intro i u v hu hv
  obtain ⟨x,X,y,Y⟩ := h.2.1 i _ ⟨u,v,hu,hv,rfl⟩
  exact ⟨⟨x,X⟩,y,Y⟩

end ConjectureLab.Pack18
