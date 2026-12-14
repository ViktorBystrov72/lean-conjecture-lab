module

public import ConjectureLab.CollatzQueryRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Error bounds in terms of the lower degrees

The cost at the two ends is independent of time. Only the residual
in degree m+1 is charged once for each replacement.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {k d j n i : ℕ} {r C : ℝ} {f : ℕ → ℝ}

def Lower (k d : ℕ) : Prop :=
  ∀ i < d, ∀ j n, j+n ≤ k → ∀ y, mixed j n i y ≤ 2*k.choose i

theorem Lower.charge (a : Lower k d) (h : Ratio k d r) (t : j+n ≤ k) (p : 0 < i)
    (z : ∀ y, 3 ∣ y → f y = 0) (b : ∀ y, |f y| ≤ C) (y : ℕ) :
    |run j n (atom i f) d y| ≤ 2*C*r^i*k.choose d := by
  have c := (abs_nonneg _).trans (b y)
  have w := h.nonneg
  rcases lt_or_ge d i with l|l
  · rw [run_atom_lt l,abs_zero]
    positivity
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' l
  calc
    _ ≤ C*mixed j n s y := run_atom_le z b _ _ _ _ _
    _ ≤ C*(2*k.choose s) := mul_le_mul_of_nonneg_left (a s (by omega) j n t y) c
    _ ≤ C*(2*(r^i*k.choose (s+i))) := by gcongr; exact h.shift
    _ = _ := by ring

theorem Lower.ends (a : Lower k d) (h : Ratio k d r) (t : j+n ≤ k) (m y : ℕ) :
    |corrected m j n d y - mixed j n d y| ≤ 2*mass m r*k.choose d := by
  induction m with
  | zero => simp [corrected_zero,mass_zero]
  | succ m ih =>
    refine (abs_sub_le _ (corrected m j n d y) _).trans ?_
    rw [corrected_succ,mass_next]
    refine (add_le_add (a.charge h t (show 0 < m+1 by omega)
      (coeff_row (m+1)).zero (coeff_le (m+1)) y) ih).trans ?_
    exact le_of_eq (by ring)

theorem Lower.interior (a : Lower k d) (h : Ratio k d r) (t : j+n ≤ k) (m y : ℕ) :
    |corrected m j n d y - corrected m 0 (j+n) d y| ≤
      8*j*budget m*r^(m+1)*k.choose d := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    have s : j+(n+1) ≤ k := by omega
    rw [show j+1+n = j+(n+1) by omega]
    refine (abs_sub_le _ (corrected m j (n+1) d y) _).trans ?_
    rw [replacement]
    refine (add_le_add (a.charge h (show j+n ≤ k by omega) (show 0 < m+1 by omega)
      (coeff_row m).error.zero (defect_le (coeff_le m)) y) (ih s)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem Lower.approx (a : Lower k d) (h : Ratio k d r) (t : j+n ≤ k) (m y : ℕ) :
    |mixed j n d y - mixed 0 (j+n) d y| ≤ errorBound k m r*k.choose d := by
  have w := h.nonneg
  have p := budget_pos m
  have l : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
  have b := a.interior h t m y
  have c : |corrected m j n d y - corrected m 0 (j+n) d y| ≤
      8*k*budget m*r^(m+1)*k.choose d := b.trans (by gcongr)
  refine (abs_sub_le _ (corrected m j n d y) _).trans ?_
  rw [abs_sub_comm (mixed j n d y)]
  refine (add_le_add (a.ends h t m y)
    ((abs_sub_le _ (corrected m 0 (j+n) d y) _).trans
      (add_le_add c (a.ends h (by simpa using t : 0+(j+n) ≤ k) m y)))).trans ?_
  exact le_of_eq (by rw [errorBound]; ring)

end
end ConjectureLab.Collatz.Census
