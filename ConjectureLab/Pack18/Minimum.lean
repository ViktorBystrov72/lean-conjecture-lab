module

public import ConjectureLab.Pack18.Construction
public import ConjectureLab.PackingEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A precise target for formalizing the remainder of the 18-square proof.
The statements below do not assert the correctness of the external verifier.
CenteredSupport is an explicit argument of the final theorem. It is a mathematical
specification of what must follow from the verified coverage and geometric guards.
-/
@[expose] public section
namespace ConjectureLab.Pack18

open ConjectureLab.PackingEndpoint

noncomputable def H : ℝ := (7 + Real.sqrt 7) / 2
noncomputable def U : ℝ := 4822876 / 1000000
noncomputable def margin (L : ℝ) := (U-L)/2

theorem window : (9:ℝ)/2 < H ∧ H < U := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
  have p := Real.sqrt_nonneg (7:ℝ)
  have l : 2 < Real.sqrt 7 := by nlinarith
  have u : Real.sqrt 7 < (2645752:ℝ)/1000000 := by
    by_contra! bad
    have := sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2645752/1000000) p |>.mpr bad
    linarith
  unfold H U
  constructor <;> linarith

/-- A true side-L container centered in the fixed test square of side U.
    The centers, components of directed sides, and tile points are all real. -/
def Centered (L : ℝ) (q : Fin 18 → Tile) : Prop :=
  (∀ i, (q i).c ^ 2 + (q i).s ^ 2 = 1) ∧
  (∀ i, ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
     (point (q i) u v).1 ∈ Set.Icc (margin L) (margin L + L) ∧
     (point (q i) u v).2 ∈ Set.Icc (margin L) (margin L + L)) ∧
  (∀ i j, i ≠ j → Disjoint (interior (q i)) (interior (q j)))

theorem center {L : ℝ} {p : Fin 18 → Tile} (h : isPacking L p) :
    ∃ q, Centered L q := by
  let q := fun i => { p i with x := (p i).x + margin L, y := (p i).y + margin L }
  have eq (i : Fin 18) (u v : ℝ) :
      point (q i) u v = point (p i) u v + (margin L, margin L) := by
    ext <;> simp [q, point] <;> ring
  refine ⟨q, h.1, ?_, ?_⟩
  · intro i u v hu hv
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h.2.1 i u v hu hv
    rw [eq]
    simp only [Prod.fst_add, Prod.snd_add, Set.mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨u,v,hu,hv,rfl⟩ ⟨a,b,ha,hb,hz⟩
    rw [eq,eq] at hz
    exact Set.disjoint_left.mp (h.2.2 i j hij)
      ⟨u,v,hu,hv,rfl⟩ ⟨a,b,ha,hb,add_right_cancel hz⟩

/-- The two orders of the wall counts are equivalent after exchanging coordinates.
    Discharging this proposition is the external part of the proof.
    This file does not include an implementation of a certificate checker. -/
def CenteredSupport : Prop :=
  ∀ (L : ℝ) (q : Fin 18 → Tile), 4 < L → L ≤ U → Centered L q →
    ∃ w : Vec, dot w w = 1 ∧
      (2 ≤ (L-3)*w.1 + (L-4)*w.2 ∨ 2 ≤ (L-4)*w.1 + (L-3)*w.2)

theorem lower_in_window (geometry : CenteredSupport) {L : ℝ} {p : Fin 18 → Tile}
    (large : 4 < L) (small : L ≤ U) (h : isPacking L p) : H ≤ L := by
  obtain ⟨q,hq⟩ := center h
  obtain ⟨w, hw, h | h⟩ := geometry L q large small hq
  · exact side_from_support w hw large h
  · apply side_from_support (w.2,w.1) _ large
    · dsimp
      linarith
    · simp only [dot] at hw ⊢
      linarith

/-- A hypothetical packing at L ≤ 4 fits in a square of side 9/2.
    This avoids any need to formalize an area argument. -/
theorem lower_real (geometry : CenteredSupport) {L : ℝ} {p : Fin 18 → Tile}
    (h : isPacking L p) : H ≤ L := by
  by_cases small : L ≤ U
  · by_cases large : 4 < L
    · exact lower_in_window geometry large small h
    · have bigger : isPacking (9/2) p := by
        refine ⟨h.1,?_,h.2.2⟩
        intro i u v hu hv
        obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := h.2.1 i u v hu hv
        exact ⟨⟨a,by linarith⟩,⟨c,by linarith⟩⟩
      exact False.elim (window.1.not_ge (lower_in_window geometry (by norm_num)
        (window.1.trans window.2).le bigger))
  · exact (window.2.trans (lt_of_not_ge small)).le

/-- Conditional minimum theorem. See CenteredSupport for its sole hypothesis. -/
theorem minimum_of_centered_support (geometry : CenteredSupport) :
    IsLeast {L : ℝ | ∃ p : Fin 18 → Tile, isPacking L p} H := by
  refine ⟨upper_bound, ?_⟩
  rintro L ⟨p,hp⟩
  exact lower_real geometry hp

end ConjectureLab.Pack18
