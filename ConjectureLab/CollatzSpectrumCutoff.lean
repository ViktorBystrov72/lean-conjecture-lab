module

public import ConjectureLab.CollatzSpectrumBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Making the common synchronization depth effective
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem Budget.scale (b : Budget a s B l) (k : ℕ) : Budget a (k+s) (B*2^k) l := by
  refine ⟨b.1,?_⟩
  rw [pow_add 2]
  linarith only [Nat.mul_le_mul_right (2^k) b.2]

theorem Budget.check (b : Budget a s B l) (pn : 0 < n) (e : orbit grow a n = 2^s)
    (k : ℕ) : checked n B k l = pool n B k := by
  refine Subset.antisymm (checked_sub _ _ _ _) (fun y v => ?_)
  obtain ⟨lt,f⟩ := mem_pool.mp v
  have g : orbit grow a (2^k*n) = 2^(k+s) := by rw [grow_scale,e,pow_add]
  exact mem_checked.mpr ⟨lt,(b.scale k).finish (j := 0) (by positivity) g f (by simpa)⟩

theorem Budget.later (b : Budget a s B l) (h : l ≤ k) : Budget a s B k := by
  refine ⟨b.1.trans h,?_⟩
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Nat.add_le_add_right h 1)
  rw [e,pow_add 10,pow_add 12]
  linarith only [Nat.mul_le_mul b.2 (Nat.pow_le_pow_left (by decide : 10 ≤ 12) i)]

theorem budget_of_stop (h : stop a s B j) :
    Budget a s B (max a (2*j)) := by
  have e : 10^(2*j)*(4^a*B) ≤ 12^(2*j)*2^s := by
    unfold stop at h
    rw [pow_add 2,pow_mul 2,show (2:ℕ)^2=4 by rfl] at h
    have step := Nat.pow_le_pow_left (by decide : 10^2*4 ≤ 12^2*3) j
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at step
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^j)
    linarith only [Nat.mul_le_mul_left (10^(2*j)) h,Nat.mul_le_mul_left (2^s) step]
  refine ⟨le_max_left _ _,?_⟩
  obtain ⟨i,t⟩ := Nat.exists_eq_add_of_le (show 2*j ≤ max a (2*j) + 1 by omega)
  rw [t,pow_add,pow_add]
  linarith only [Nat.mul_le_mul e (Nat.pow_le_pow_left (by decide : 10 ≤ 12) i)]

theorem effective (pn : 0 < n) (e : orbit grow a n = 2^s)
    (h : OrderAtMost (count n B) D) (t : max a (2*(D+1)) ≤ k) :
    count n B k = (pool n B k).card := by
  rw [count,((budget_of_stop ((degree_iff pn e).mp h)).later t).check pn e]

end
end ConjectureLab.Collatz.Spectrum
