module

public import ConjectureLab.CollatzHistoryVerify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first possible loss among paths with short gaps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem Short.optimal (a : Short d t x z) (h : d ≤ 19) : Optimal d t x z := by
  obtain ⟨o,b,w⟩ := a.spec
  cases d with
  | zero =>
    cases a
    exact base b
  | succ d =>
    have r : Read (d+1) x t z := ⟨image_of_path w,b⟩
    obtain ⟨s,y,c⟩ := exists_odd (r.unit (by omega) (by omega)) b (d+1)
    have l := compare_paths a c b (show 1*z = 1*z+0 by omega) (by decide) h h certificate
    simp only [one_mul] at l
    obtain ⟨rfl,rfl⟩ := odd_pow_unique o c.odd (le_antisymm l (c.least w))
    exact c

theorem Short.retain (a : Short d t x z) (h : d ≤ 19) : Retain d x := by
  obtain ⟨o,b,w⟩ := a.spec
  exact ⟨o,(optimal_iff o ⟨image_of_path w,b⟩).mp (a.optimal h)⟩

/-- Verify a prescribed gap list, including oddness of the final point. -/
def check : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], x, t, z => decide (x%2 = 1 ∧ x = z ∧ t = 0)
  | g::gs, x, t, z =>
    decide (x%2 = 1 ∧ (g = 1 ∨ g = 2) ∧ (3*x+1)%2^g = 0 ∧ g ≤ t) &&
      check gs ((3*x+1)/2^g) (t-g) z

theorem Short.prepend (a : Short d t y z) (o : ¬2 ∣ x)
    (h : k = 1 ∨ k = 2) (r : 3*x+1=2^k*y) : Short (d+1) (k+t) x z := by
  induction a with
  | start y b =>
    simpa only [Nat.zero_add,Nat.add_zero] using Short.last (.start _ o) h r b
  | @last d t a b g c _ f e u ih =>
    rw [← Nat.add_assoc]
    exact .last (ih r) f e u

theorem check_sound {gs : List ℕ} (h : check gs x t z = true) :
    Short gs.length t x z := by
  induction gs generalizing t x with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    obtain ⟨o,rfl,rfl⟩ := h
    exact .start _ (by omega)
  | cons g gs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨o,k,b,l⟩,a⟩ := h
    have r := (ih a).prepend (x:=x) (by omega) k
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero b)).symm
    rw [Nat.add_sub_of_le l] at r
    exact r

theorem twenty : Short 20 33 8979021817 3644720795 := by
  exact check_sound (gs:=[2,1,2,1,2,1,2,1,2,1,1,2,2,2,2,2,2,2,2,1]) (by decide +kernel)

theorem Short.drop (a : Short d t x z) (p : Path s d y z) (l : 2^t*y < 2^s*x) :
    Drop d x := by
  by_contra h
  obtain ⟨o,b,f⟩ := a.spec
  exact l.not_ge (((optimal_iff o ⟨image_of_path f,b⟩).mpr h).least p)

theorem smaller : Drop 20 8979021817 := by
  have p : Path 30 20 1122377727 3644720795 := by unfold Partners.Path; decide +kernel
  exact twenty.drop p (by decide)

theorem first_short_loss :
    IsLeast {d : ℕ | ∃ t x z, Short d t x z ∧ Drop d x} 20 := by
  refine ⟨⟨_,_,_,twenty,smaller⟩,?_⟩
  rintro d ⟨t,x,z,a,b⟩
  exact le_of_not_gt fun l => (a.retain (by omega)).2 b

end
end ConjectureLab.Collatz.Histories
