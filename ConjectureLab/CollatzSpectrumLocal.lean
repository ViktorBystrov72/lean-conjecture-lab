module

public import ConjectureLab.CollatzSpectrumTop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The finite degree just below the given start
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- The cutoff n is always strictly below the limiting height, even
on a hypothetical nonrepeating orbit. -/
theorem local_below (pn : 0 < n) : Below n n :=
  ⟨1,by simpa [orbit,mul_comm] using increases pn 0⟩

def degree (n : ℕ) := if p : 0 < n then Nat.find ((below_iff p).mp (local_below p)) else 0

theorem local_bound (pn : 0 < n) : Bound n n (degree n) := by
  rw [degree,dite_eq_left pn]
  exact Nat.find_spec _

theorem local_top (pn : 0 < n) :
    degree n = 0 ∨ (row n n (degree n)).Nonempty := by
  by_cases a : degree n = 0
  · exact .inl a
  right
  by_contra e
  have f : Bound n n (degree n-1) := by
    intro j w h
    have ne : degree n ≠ j := by rintro rfl; exact e ⟨w,h⟩
    have := local_bound pn h
    omega
  have le : degree n ≤ degree n-1 := by
    conv_lhs => rw [degree,dite_eq_left pn]
    exact Nat.find_min' _ f
  omega

theorem local_lower (pn : 0 < n) :
    ∀ᶠ k in atTop, (k+1)^degree n ≤ cost (degree n)*(count n n k+1) := by
  rcases local_top pn with a|⟨w,a⟩
  · rw [a]
    exact Eventually.of_forall fun k => by simp [cost]; omega
  filter_upwards [row_lower a] with k h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem reaches_upper (pn : 0 < n) (r : ReachesOne step n) (l : 3*B ≤ 4*n) :
    OrderAtMost (count n B) (degree n+1) := by
  obtain ⟨a,s,e⟩ := (reaches_iff_grow pn).mp r
  have b := (degree_iff pn e).mp (local_bound pn).order
  apply (degree_iff pn e).mpr
  unfold stop at *
  rw [show s+2*(degree n+1+1)=s+2*(degree n+1)+2 by omega,pow_add 2,pow_succ 3]
  linarith only [b,Nat.mul_le_mul_left (4^a*3^(degree n+1)) l]

end
end ConjectureLab.Collatz.Spectrum
