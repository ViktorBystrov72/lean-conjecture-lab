module

public import ConjectureLab.CollatzMinimumExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A recurrence test for the absence of escape

Every tail must feature ten equal odd parts at distinct depths
if all orbits repeat. Conversely, even two equal odd parts in
every tail exclude escape. Neither condition is assumed here.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem overflow_limit (h : NoEscape) (N : ℕ) : Tendsto (overflow N) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have p : 0 < 3*(log 32-log 31) :=
    mul_pos (by norm_num) (sub_pos.mpr (log_lt_log (by norm_num) (by norm_num)))
  obtain ⟨K,v⟩ := exists_nat_gt ((B+N+21+9*(∑' j, bill j))/(3*(log 32-log 31)))
  rw [div_lt_iff₀ p] at v
  obtain ⟨d,l⟩ := unbounded h (32^K)
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop N] with D m n
  obtain ⟨k,a,b⟩ := exists_nat_pow_near (normalized_ge D) (by norm_num : (1:ℝ)<32)
  have t : K ≤ k := Nat.le_of_lt_succ (by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<32)).mp
    exact (l.trans_le (normalized_strict.monotone m)).trans b)
  have g := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr t) p.le
  linarith only [v,g,excess_bound n a b]

def Recurrent (r : ℕ) := ∀ N : ℕ, ∃ D y, r ≤ (visits N D y).card

theorem ten (h : NoEscape) : Recurrent 10 := by
  intro N
  obtain ⟨D,l⟩ := ((overflow_limit h N).eventually (eventually_gt_atTop 0)).exists
  by_contra! e
  have w : overflow N D = 0 := by
    refine sum_eq_zero fun y _ => ?_
    have b := e D y
    rw [show extra N D y = 0 by unfold extra; omega]
    simp
  exact l.ne' w

theorem Recurrent.weaken (h : Recurrent r) (e : s ≤ r) : Recurrent s := by
  intro N
  obtain ⟨D,y,a⟩ := h N
  exact ⟨D,y,e.trans a⟩

theorem visits_single (f : Set.InjOn target (Set.Ici N)) (D y : ℕ) :
    (visits N D y).card ≤ 1 := by
  refine card_le_one.mpr fun i mi j mj => ?_
  obtain ⟨l,_,u⟩ := visits_mem.mp mi
  obtain ⟨r,_,v⟩ := visits_mem.mp mj
  exact f l r (u.trans v.symm)

theorem pair_excludes_escape (h : Recurrent 2) : NoEscape := by
  by_contra bad
  obtain ⟨N,f⟩ := targets_separate bad
  obtain ⟨D,y,a⟩ := h N
  have b := visits_single f D y
  omega

theorem recurrence_iff (l : 2 ≤ r) (u : r ≤ 10) :
    Recurrent r ↔ NoEscape :=
  ⟨fun h => pair_excludes_escape (h.weaken l),fun h => (ten h).weaken u⟩

theorem separate_iff : (∃ N, Set.InjOn target (Set.Ici N)) ↔ ¬NoEscape := by
  refine ⟨?_,targets_separate⟩
  rintro ⟨N,f⟩ h
  obtain ⟨D,y,a⟩ := ten h N
  have b := visits_single f D y
  omega

end
end Minima
end ConjectureLab.Collatz
