module

public import ConjectureLab.CollatzLeftCount
public import ConjectureLab.CollatzTallyDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Disjoint prefixes from a single cycle

Removing a binary digit from a contact reveals a boundary prefix.
Two available contacts at one input therefore have the same destination.
A least cycle reaches that destination from just one position.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

theorem Contact.drop (f : Contact x z w) : ∃ a, x/2/3^a = w := by
  obtain ⟨a,e⟩ := f.2
  refine ⟨a,?_⟩
  rw [Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul,e]
  omega

theorem Contact.half (f : Contact x z w) (g : Lower A z b w) (h : Region A) : A (x/2) := by
  obtain ⟨a,e⟩ := f.drop
  exact h.extend_three a (e.symm ▸ g.dst.1)

theorem Contact.same (h : Region A) (f : Contact x z w) (l : Leaf A w)
    (g : Contact x a y) (r : Leaf A y) : w=y := by
  obtain ⟨_,e⟩ := f.drop
  obtain ⟨_,d⟩ := g.drop
  exact Tally.leaves_unique h l r e d

theorem LowerCycle.next_inj (c : LowerCycle A Z B q) (h : Region A)
    (li : i < q) (lj : j < q) (eq : Z (i+1) = Z (j+1)) : i=j := by
  have no {i j : ℕ} (less : i < j) (small : j < q) (e : Z (i+1) = Z (j+1)) : False := by
    rcases lt_or_eq_of_le (show j+1 ≤ q from small) with lt|last
    · exact c.simple h (by omega : i+1 < j+1) lt e
    · rw [last,c.loop] at e
      exact c.least _ (Nat.succ_pos _) (by omega) e
  exact le_antisymm (le_of_not_gt (fun gt => no gt li eq.symm))
    (le_of_not_gt (fun gt => no gt lj eq))

theorem LowerCycle.unique (c : LowerCycle A Z B q) (h : Region A) (li : i < q) (lj : j < q)
    (f : Contact x (Z i) (Z (i+1))) (g : Contact x (Z j) (Z (j+1))) : i=j :=
  c.next_inj h li lj (Contact.same h f (c.inside _) g (c.inside _))

def Marked (Z : ℕ → ℕ) (q x : ℕ) : Prop := ∃ i < q, Contact x (Z i) (Z (i+1))

theorem LowerCycle.score_one (c : LowerCycle A Z B q) (h : Region A)
    (m : Marked Z q x) : score Z q x = 1 := by
  obtain ⟨i,li,ci⟩ := m
  unfold score
  rw [sum_eq_single_of_mem i (mem_range.mpr li)]
  · exact event_one.mpr ci
  · exact fun j hj ne => event_zero.mpr fun f => ne (c.unique h (mem_range.mp hj) li f ci)

theorem score_zero (m : ¬Marked Z q x) : score Z q x = 0 :=
  sum_eq_zero fun j hj => event_zero.mpr fun f => m ⟨j,mem_range.mp hj,f⟩

open scoped Classical in
def positions (Z : ℕ → ℕ) (q : ℕ) (X : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  (range p).filter (fun i => Marked Z q (X i))

theorem mem_positions : i ∈ positions Z q X p ↔ i < p ∧ Marked Z q (X i) := by
  simp [positions]

theorem LowerCycle.size (c : LowerCycle A Z B q) (h : Region A) (X : ℕ → ℕ) (p : ℕ) :
    total Z q X p = (positions Z q X p).card := by
  classical
  have eq (i : ℕ) (_ : i ∈ range p) :
      score Z q (X i) = if Marked Z q (X i) then 1 else 0 := by
    split
    · exact c.score_one h (by assumption)
    · exact score_zero (by assumption)
  unfold total positions
  rw [sum_congr rfl eq,← sum_filter]
  simp

end
end CutPairs
end ConjectureLab.Collatz
