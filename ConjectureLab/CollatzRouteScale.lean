module

public import ConjectureLab.CollatzRouteArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size and time of a route to a prescribed residue
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

theorem Inverse.growth (h : Inverse t d y z) : 2^t*z ≤ 2^(2*d)*y := by
  induction h with
  | root => exact le_rfl
  | @add v y z k d e _ _ _ p edge ih =>
    rw [pow_add,mul_assoc,← edge]
    calc
      _ ≤ 2^k*(4*z) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*(2^k*z) := by ring
      _ ≤ 4*(2^(2*d)*y) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [mul_add,mul_one,pow_add]; ring

theorem Inverse.room (h : Inverse t d y z) (l : 2*d+2*b+1 ≤ t) :
    3^b*(2*z) ≤ y := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2*d))
  apply le_trans _ h.growth
  calc
    _ ≤ 2^(2*d)*(2^(2*b)*(2*z)) := by
      rw [pow_mul 2 2 b]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide : (3:ℕ) ≤ 2^2) b))
    _ = 2^(2*d+2*b+1)*z := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)

/-- One time and one depth work simultaneously for all targets and
all prescribed residues. -/
structure Budget (b d t : ℕ) : Prop where
  positive : 0 < d
  space : 2*d+2*b+1 ≤ t
  covers : Covers b d t

theorem Budget.arrival (h : Budget b d t) (a : ¬3 ∣ z) (x : ℕ) :
    ∃ y, y ≡ x [MOD 3^b] ∧ y%2=1 ∧ 3^b*(2*z) ≤ y ∧
      Inverse t d y z ∧ Fusion.First t d y z := by
  obtain ⟨y,u,v⟩ := h.covers.inverse h.positive a x
  exact ⟨y,v,u.odd h.positive,u.room h.space,u,u.first⟩

theorem Budget.relax (h : Budget b d t) (l : k ≤ b) : Budget k d t := by
  refine ⟨h.positive,by have := h.space; omega,?_⟩
  intro y hy
  obtain ⟨u,p,q⟩ := h.covers y hy
  exact ⟨u,p,q.of_dvd (pow_dvd_pow 3 (by omega))⟩

theorem budgets :
    ∃ C J : ℕ, ∀ b : ℕ, 128 ≤ b → ∃ d t,
      t ≤ C*b*readout b^J ∧ Budget b d t := by
  obtain ⟨C,J,g⟩ := covered
  refine ⟨168*C,J,?_⟩
  intro b p
  obtain ⟨w,l,u,f,_⟩ := g b p
  obtain ⟨h,q⟩ := width_bounds w
  have ne : w ≠ [] := by rintro rfl; simp at l; omega
  refine ⟨3*w.length+1,width w+4,?_,by omega,by omega,f.covers ne (by omega)⟩
  rw [mul_assoc,mul_assoc,← mul_assoc C]
  omega

end
end ConjectureLab.Collatz.Route
