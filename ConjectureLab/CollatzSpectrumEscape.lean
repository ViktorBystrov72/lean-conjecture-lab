module

public import ConjectureLab.CollatzSpectrumAvoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Only finitely many rows below a witnessed height on escape
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem propagate (e : a*(B*3^m) < b*orbit grow m n) (h : m ≤ j) :
    a*(B*3^j) < b*orbit grow j n := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  have g := Nat.mul_le_mul_left b (grow_lower (orbit grow m n) u)
  rw [grow_add,pow_add]
  exact (show a*(B*(3^m*3^u)) < b*(3^u*orbit grow m n) by
    linarith only [Nat.mul_lt_mul_of_pos_left e (show 0 < 3^u by positivity)]).trans_le g

theorem escape_bound (pn : 0 < n) (inj : InjectiveOrbit n) (h : Below n B) :
    ∃ D, Bound n B D := by
  obtain ⟨m,c⟩ := h
  let L := B*3^m+1
  have e : (L+1)*(B*3^m) < L*orbit grow m n := by
    calc
      _ < L*L := by unfold L; nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ c
  obtain ⟨Z,g⟩ := uniform_growth L
  obtain ⟨D,f⟩ := eventually_atTop.1 (avoid pn inj Z)
  refine ⟨D+m,?_⟩
  intro j w hw
  by_contra! hj
  obtain ⟨lo,a,_⟩ := mem_row.mp hw
  have u := g w (nonrepeating pn inj a) (f j (by omega) w a)
  obtain ⟨l,s⟩ := a
  have le := u l
  have gt := propagate (j := j+l) e (by omega)
  rw [grow_add,s,pow_add] at gt
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (L+1)
    (Nat.mul_le_mul_left (3^l) lo.le)).trans_eq
      (show (L+1)*(3^l*(B*3^j)) = (L+1)*(B*(3^j*3^l)) by ring))) (gt.trans_le le)

end
end ConjectureLab.Collatz.Spectrum
