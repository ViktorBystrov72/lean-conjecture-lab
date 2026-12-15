module

public import ConjectureLab.CollatzLinearSyncShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rows still to be synchronized and their largest odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearSync

open Finset Partners Real Synchronization Tilt
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W D J M : ℕ}

variable {S : Finset Row} {P R : Row} {ξ : ℝ}

def act (S : Finset Row) (t z : ℕ) := S.image (branch t z)

def Valid (S : Finset Row) (ξ : ℝ) := ∀ P ∈ S, 0 ≤ residual ξ P

def Below (S : Finset Row) (n : ℕ) := ∀ P ∈ S, P.1 ≤ n

def Top (S : Finset Row) (R : Row) := R ∈ S ∧ Below S R.1

def Unique (S : Finset Row) (R : Row) := ∀ P ∈ S.erase R, P.1 < R.1

theorem top_exists (h : S.Nonempty) : ∃ R, Top S R := exists_max_image S Prod.fst h

theorem act_mem (p : P ∈ S) (t z : ℕ) : branch t z P ∈ act S t z :=
  mem_image_of_mem _ p

theorem act_size (S : Finset Row) (t z : ℕ) : (act S t z).card ≤ S.card :=
  card_image_le

theorem act_add (S : Finset Row) (t s y z : ℕ) :
    act S (t+s) (2^t*z+y) = act (act S t y) s z := by
  simp only [act,image_image,Function.comp_def,funext (branch_add t s z y)]

theorem centre_add (ξ : ℝ) (t s y z : ℕ) :
    centre ξ (t+s) (2^t*z+y) = centre (centre ξ t y) s z := by
  unfold centre
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem Valid.act (h : Valid S ξ) (t z : ℕ) : Valid (act S t z) (centre ξ t z) := by
  intro Q e
  obtain ⟨P,p,rfl⟩ := mem_image.mp e
  exact rest_nonneg (h _ p) _ _

theorem branch_bounds (P : Row) (t z : ℕ) :
    P.1 ≤ (branch t z P).1 ∧ (branch t z P).1 ≤ P.1+t :=
  ⟨Nat.le_add_right _ _,Nat.add_le_add_left (oddSteps_le _ _) _⟩

theorem Below.act (h : Below S n) (t z : ℕ) : Below (act S t z) (n+t) := by
  intro Q e
  obtain ⟨P,p,rfl⟩ := mem_image.mp e
  exact (branch_bounds P t z).2.trans (Nat.add_le_add_right (h P p) _)

theorem Top.next (h : Top S R) (e : Unique S R) (i : ℕ) :
    Top (act S 1 i) (branch 1 i R) := by
  refine ⟨act_mem h.1 _ _,?_⟩
  intro Q q
  obtain ⟨P,p,rfl⟩ := mem_image.mp q
  rcases eq_or_ne P R with rfl|g
  · exact le_rfl
  exact (branch_bounds P 1 i).2.trans (le_trans (e _ (mem_erase.mpr ⟨g,p⟩))
    (branch_bounds R 1 i).1)

end
end ConjectureLab.Collatz.LinearSync
