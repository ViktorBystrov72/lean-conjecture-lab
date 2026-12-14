module

public import ConjectureLab.CollatzSparseThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Concatenate groups with bounded pattern count

Write the bound on the initial integer as 2^m. In each group the
sum of elapsed time, m and a fixed constant grows by a factor of at
most three. The number of blocks per group can be arbitrarily large.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

def GroupBound (l K W : ℕ) : Prop :=
  ∀ k ≤ K, ∀ x t m, 0 < x → x ≤ 2^m → Blocks l k x t →
    ¬Short l x t → t ≤ W+2*m

theorem RationalCase.groups (S : RationalCase) (l K : ℕ) :
    ∃ W : ℕ, GroupBound l K W := by
  obtain ⟨C,_,bound⟩ := S.bound l K 1
  refine ⟨C,?_⟩
  intro k le x t m px hi b av
  have f := bound k le x t px b av
  rw [pow_one] at f
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,mul_comm 2 m,pow_mul]
  exact f.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hi _))

theorem increase (x t : ℕ) : orbit shortcut t x ≤ 2^t*x := by
  induction t generalizing x with
  | zero => simp [orbit]
  | succ t ih =>
    have e : shortcut x ≤ 2*x := by unfold shortcut; split <;> omega
    rw [orbit,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ e)

theorem GroupBound.estimate (f : GroupBound l K W) (g : ℕ) (count : k ≤ K*g)
    (px : 0 < x) (hi : x ≤ 2^m) (e : Blocks l k x t) (av : ¬Short l x t) :
    t+(m+W) ≤ 3^g*(m+W) := by
  induction g generalizing x m t k with
  | zero =>
    rw [mul_zero] at count
    obtain rfl := Nat.eq_zero_of_le_zero count
    cases e
    simp
  | succ g ih =>
    rw [Nat.mul_succ] at count
    rcases le_or_gt k K with le|gt
    · have z := f k le x t m px hi e av
      exact (show t+(m+W) ≤ 3*(m+W) by omega).trans
        (Nat.mul_le_mul_right _ (Nat.le_pow (Nat.succ_pos g)))
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le gt.le
    obtain ⟨s,r,rfl,b,c⟩ := e.split
    have h := f K le_rfl x s m px hi b (fun a => av (a.extend (Nat.le_add_right _ _)))
    have size : orbit shortcut s x ≤ 2^(s+m) := by
      rw [pow_add]
      exact (increase _ _).trans (Nat.mul_le_mul_left _ hi)
    have later := ih (show j ≤ K*g by omega) (shortcut_positive px s) size c
      (fun a => av a.prepend)
    calc
      _ = r+(s+m+W) := by omega
      _ ≤ _ := later.trans ((Nat.mul_le_mul_left (3^g)
        (show s+m+W ≤ 3*(m+W) by omega)).trans_eq (by rw [pow_succ,mul_assoc]))

end
end Sparse
end ConjectureLab.Collatz
