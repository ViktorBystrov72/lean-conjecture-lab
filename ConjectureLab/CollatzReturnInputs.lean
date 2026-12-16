module

public import ConjectureLab.CollatzReturnCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading the odd inputs of a finite segment

The list of odd inputs is indexed from zero. The number of preceding
halvings need not be bounded. The last value of the segment is excluded
from the list, even if the last step is a division that gives an odd value.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

noncomputable section
open Finset Real Periods

variable {x H k t d r i : ℕ}

def charge (x : ℕ) : ℝ := log (3*(x:ℝ)+1) - log 3 - log x

theorem charge_bounds (p : 10000 ≤ x) :
    0 ≤ charge x ∧ 9999/10000 ≤ 3*x*charge x ∧ 3*x*charge x ≤ 1 := by
  have a : (10000:ℝ) ≤ x := by exact_mod_cast p
  have b : (0:ℝ) < x := by linarith
  have u := log_change (H:=3*x) (x:=3*x) (y:=3*x+1) (by omega) le_rfl (by omega) 1 le_rfl
  push_cast at u
  rw [log_mul (by norm_num) b.ne'] at u
  have e := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 3*x / (3*x+1))
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) b.ne'] at e
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)] at e
  have l : 1 ≤ (3*x+1)*charge x := by unfold charge; linarith only [e]
  have pos := nonneg_of_mul_nonneg_right (zero_le_one.trans l) (by positivity : (0:ℝ) < 3*x+1)
  have v : 3*x*charge x ≤ 1 := by unfold charge; linarith only [u]
  refine ⟨pos,?_,v⟩
  linarith only [l,v,mul_le_mul_of_nonneg_right a pos]

/-- A bound on just the odd entries suffices for the lower cost estimate. -/
def OddCap (M x k : ℕ) : Prop :=
  ∀ i < k, orbit step i x % 2 = 1 → orbit step i x ≤ M

theorem OddCap.part {M j : ℕ} (h : OddCap M x k) (l : i+j ≤ k) :
    OddCap M (orbit step i x) j := by
  intro s hs
  rw [← travel]
  exact h _ (by omega)

theorem High.inputs (h : High H x k) (p : 0 < H) (a : counts k x = (t,d)) :
    ∃ Y : ℕ → ℕ, (∀ i < d, ∃ j < k, ∃ s,
      counts j x = (s,i) ∧ Y i = orbit step j x ∧ Y i % 2 = 1) ∧
      log (orbit step k x) - log x + gap t d = ∑ i ∈ range d, charge (Y i) := by
  induction k generalizing x t d with
  | zero =>
    simp only [counts,Prod.mk.injEq] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨id,by simp,by simp [orbit,gap]⟩
  | succ k ih =>
    obtain ⟨s,u,e⟩ : ∃ s u, counts k (step x) = (s,u) := ⟨_,_,rfl⟩
    obtain ⟨Y,m,z⟩ := ih h.tail e
    have f := h.start
    simp only [counts,e] at a
    split at a
    · rename_i even
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      refine ⟨Y,fun i l => ?_,?_⟩
      · obtain ⟨j,b,t,c,r,o⟩ := m i l
        exact ⟨j+1,by omega,t+1,by simp only [counts,even,ite_true,c],r,o⟩
      have v : (x:ℝ) = 2*step x := by
        exact_mod_cast (show x = 2*step x by rw [step,ite_eq_left even]; omega)
      have q : (0:ℝ) < step x := by exact_mod_cast p.trans_le h.tail.start
      have g : log x = log 2 + log (step x) := by rw [v,log_mul (by norm_num) q.ne']
      rw [orbit,g,← z,gap,gap,Nat.cast_add_one]
      ring
    · rename_i odd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      let Z : ℕ → ℕ := fun i => if i=0 then x else Y (i-1)
      refine ⟨Z,fun i l => ?_,?_⟩
      · cases i with
        | zero => exact ⟨0,by omega,0,rfl,rfl,by change x%2=1; omega⟩
        | succ i =>
          obtain ⟨j,b,t,c,r,o⟩ := m i (by omega)
          exact ⟨j+1,by omega,t,by simp only [counts,odd,ite_false,c],by simpa [Z,orbit] using r,
            by simpa [Z] using o⟩
      have v : (step x:ℝ) = 3*x+1 := by rw [step,ite_eq_right odd]; push_cast; rfl
      rw [sum_range_succ',orbit]
      simp only [Z,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,ite_true]
      rw [← z,charge,← v,gap,gap,Nat.cast_add_one]
      ring

/-- Cut just after a prescribed number of odd departures. -/
theorem cut (a : counts k x = (t,d)) (l : r ≤ d) :
    ∃ j ≤ k, ∃ s u, t = s+u ∧ counts j x = (s,r) ∧
      counts (k-j) (orbit step j x) = (u,d-r) := by
  induction k generalizing x t d r with
  | zero =>
    simp only [counts,Prod.mk.injEq] at a
    exact ⟨0,le_rfl,0,0,by omega,by simp [counts]; omega,by simp [counts]; omega⟩
  | succ k ih =>
    by_cases hr : r=0
    · subst r
      exact ⟨0,by omega,0,t,by omega,rfl,by simpa [orbit] using a⟩
    obtain ⟨s,u,e⟩ : ∃ s u, counts k (step x) = (s,u) := ⟨_,_,rfl⟩
    simp only [counts,e] at a
    split at a
    · rename_i even
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      obtain ⟨j,b,i,v,h,c,z⟩ := ih e l
      exact ⟨j+1,by omega,i+1,v,by omega,by simp [counts,even,c],
        by rw [Nat.succ_sub_succ_eq_sub,orbit]; exact z⟩
    · rename_i odd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      obtain ⟨j,b,i,v,h,c,z⟩ := ih (r:=r-1) e (by omega)
      exact ⟨j+1,by omega,i,v,h,by simp [counts,odd,c,show r-1+1=r by omega],
        by rw [Nat.succ_sub_succ_eq_sub,orbit,show u+1-r=u-(r-1) by omega]; exact z⟩

end
end ConjectureLab.Collatz.Returns
