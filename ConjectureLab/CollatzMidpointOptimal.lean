module

public import ConjectureLab.CollatzMidpointSummability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform gap above all rival paths

Fix a maximum-weight start of an escaping component. A positive
fractional gap works for every prefix of this start and every
competing path with a different pair of labels to the same endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

theorem gain_eq (e : gain t u = gain i j) : t = i ∧ u = j := by
  apply direct_eq
  simpa only [gain,inv_div] using congrArg Inv.inv e

def Strongest (n : ℕ) : Prop := ∀ x, 0 < x → Linked n x → survival x ≤ survival n

/-- A single real ratio works for the entire component. -/
theorem below_max (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ x, survival x < survival n → survival x ≤ r*survival n := by
  classical
  obtain ⟨B,h⟩ := some_threshold pn inj
  have w := (survival_positive_iff pn).mpr inj
  let S := (range (2*B)).filter fun x => survival x < survival n
  have bound (x : ℕ) (hx : x ∉ range (2*B)) : survival x ≤ (1/2:ℝ)*survival n := by
    by_contra! l
    have a : 1 ≤ ((2*B:ℕ):ℝ)*survival x := by
      push_cast
      have b := mul_le_mul_of_nonneg_left l.le (by positivity : (0:ℝ) ≤ 2*B)
      linarith only [b,h]
    exact hx (mem_range.mpr (outer_bound a le_rfl))
  by_cases e : S.Nonempty
  · obtain ⟨x,hx,m⟩ := exists_max_image S survival e
    have l := (mem_filter.mp hx).2
    refine ⟨max (1/2) (survival x/survival n),le_max_of_le_left (by norm_num),
      max_lt (by norm_num) ((div_lt_one w).mpr l),?_⟩
    intro y p
    rw [max_mul_of_nonneg _ _ w.le,div_mul_cancel₀ _ w.ne']
    by_cases hy : y ∈ range (2*B)
    · exact le_max_of_le_right (m _ (mem_filter.mpr ⟨hy,p⟩))
    exact le_max_of_le_left (bound y hy)
  exact ⟨1/2,by norm_num,by norm_num,fun x p =>
    bound x (fun hx => e ⟨x,mem_filter.mpr ⟨hx,p⟩⟩)⟩

def Dominant (n : ℕ) (r : ℝ) : Prop :=
  ∀ ⦃t u y i j x⦄, Path t u n y → Path i j x y → (t ≠ i ∨ u ≠ j) →
    gain i j ≤ r * gain t u

theorem dominant (pn : 0 < n) (inj : InjectiveOrbit n) (m : Strongest n) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ Dominant n r := by
  obtain ⟨r,p,l,b⟩ := below_max pn inj
  refine ⟨r,p,l,?_⟩
  intro t u y i j x a c ne
  have w := (survival_positive_iff pn).mpr inj
  have wy : 0 < survival y := by
    rw [← gain_balance a] at w
    exact pos_of_mul_pos_right w (gain_pos _ _).le
  have px := pos_of_image (show 0 < orbit grow j x by
    have py := shortcut_positive pn t
    rw [a.1] at py
    rw [image_of_path c]
    exact Nat.mul_pos (Nat.two_pow_pos _) py)
  have s : survival x < survival n := by
    apply lt_of_le_of_ne (m x px ⟨_,_,a.1.trans c.1.symm⟩)
    intro e
    rw [← gain_balance c,← gain_balance a] at e
    obtain ⟨rfl,rfl⟩ := gain_eq (mul_right_cancel₀ wy.ne' e)
    simp at ne
  apply le_of_mul_le_mul_right _ wy
  rw [mul_assoc,gain_balance a,gain_balance c]
  exact b x s

end
end Midpoints
end ConjectureLab.Collatz
