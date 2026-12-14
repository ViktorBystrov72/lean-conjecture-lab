module

public import ConjectureLab.CollatzRoundGridTable
public import ConjectureLab.CollatzRoundPaidTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total charge from the next octave onwards
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

theorem available (n : ℕ) : (∑ i ∈ range n, cap (1+i)) ≤ 31122/100000 := by
  obtain ⟨a,b,c,d,e⟩ := prefix_bounds
  simp only [cap,← Nat.add_assoc,sum_add_distrib,← mul_sum]
  linarith only [remainder 15 n total_budget a,remainder 16 n total_budget b,
    remainder 17 n total_budget c,remainder 18 n total_budget d,remainder 19 n total_budget e]

theorem aggregate (n : ℕ) :
    (∑ x ∈ Ico (edge 19) (edge (19+n)), tax x) ≤ ∑ i ∈ range n, cap (1+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,
      ← sum_Ico_consecutive _ (edge_mono (Nat.le_add_right 19 n))
        (edge_mono (Nat.le_succ (19+n))),
      sum_range_succ,tax_interval (show 18 ≤ 19+n by omega)]
    exact add_le_add ih (by simpa only [← Nat.add_assoc] using cap_bound (1+n))

theorem total (S : Finset ℕ) (h : ∀ x ∈ S, 3145728 ≤ x) :
    (∑ x ∈ S, tax x) ≤ 31122/100000 := by
  let n := S.sup id
  have sub : S ⊆ Ico (edge 19) (edge (19+n)) := by
    intro x l
    refine mem_Ico.mpr ⟨h x l,?_⟩
    have u : x ≤ n := le_sup (f:=id) l
    have v := Nat.lt_two_pow_self (n:=19+n)
    rw [edge]
    omega
  exact (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => tax_nonneg i)).trans
    ((aggregate n).trans (available n))

def costAt (x : ℕ) := if 3145728 ≤ x then tax x else 0

theorem costAt_nonneg (x : ℕ) : 0 ≤ costAt x := by
  rw [costAt]; split
  · exact tax_nonneg _
  exact le_rfl

theorem costAt_sum (S : Finset ℕ) : (∑ x ∈ S, costAt x) ≤ 31122/100000 := by
  unfold costAt
  rw [← sum_filter]
  exact total _ (fun _ h => (mem_filter.mp h).2)

end
end ConjectureLab.Collatz.Rounding
