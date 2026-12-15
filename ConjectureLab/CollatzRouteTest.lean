module

public import ConjectureLab.CollatzRouteScan
public import ConjectureLab.CollatzQueryTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sparse count test in short intervals below prescribed rational centers
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Filter

/-- At each target one may choose the most favorable initial residue.
Neither the landing time nor the odd count is tested. -/
def test (n B : ℕ) : Bool :=
  (List.range (n+1)).all fun z =>
    decide (z ≤ 1 ∨ 3 ∣ z) || (List.range (2^n)).any fun r =>
      decide ((remaining n (n^2) (2*n^2) B z r).card < 2^(n^2/165))

theorem test_iff : test n B ↔ ∀ z ≤ n, 1 < z → ¬3 ∣ z → ∃ r < 2^n,
    (remaining n (n^2) (2*n^2) B z r).card < 2^(n^2/165) := by
  simp only [test,List.all_eq_true,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h z a b c
    exact (h z a).resolve_left (by omega)
  intro h z a
  by_cases u : z ≤ 1 ∨ 3 ∣ z
  · exact Or.inl u
  exact Or.inr (h z a (by omega) (by omega))

theorem pass (h : CollatzConjecture) (n : ℕ) : ∃ B, test n B := by
  obtain ⟨B,v⟩ := Census.common_deadline h (2^(2*n^2)*n)
  refine ⟨B,test_iff.mpr fun z a b _ => ⟨0,Nat.two_pow_pos _,?_⟩⟩
  rw [remaining_empty b (fun x p g => ?_),card_empty]
  · exact Nat.two_pow_pos _
  obtain ⟨j,l,w⟩ := v _ p (g.trans (Nat.mul_le_mul_left _ a))
  exact ⟨j,l,w.1⟩

theorem fail (h : ¬CollatzConjecture) :
    ∀ᶠ n : ℕ in atTop, ∀ B, ¬ test n B := by
  obtain ⟨z,p,u,f⟩ := floor_exists h
  filter_upwards [windows (q := 1) (by decide),eventually_ge_atTop z] with n w a
  intro B b
  obtain ⟨r,l,g⟩ := test_iff.mp b z a p u
  have e : early (n^2) ≤ 2*n^2 := by unfold early Routing.clock; omega
  exact g.not_ge (remaining_lower f p (w _ _ (by rw [pow_one]) e z u r l))

theorem criterion :
    CollatzConjecture ↔ ∀ N, ∃ n ≥ N, ∃ B, test n B := by
  refine ⟨fun h N => ⟨N,le_rfl,pass h N⟩,?_⟩
  intro h
  by_contra a
  obtain ⟨N,w⟩ := eventually_atTop.mp (fail a)
  obtain ⟨n,g,B,b⟩ := h N
  exact w n g B b

end
end ConjectureLab.Collatz.Route
