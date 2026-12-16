module

public import ConjectureLab.CollatzHeightPacking
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered pairs of folded levels

The pivot fixes all ranks, including the positions where adding 389
does not cross the end of the grid. These edges are disjoint. On
each such edge the compulsory halving forces the levels to be ordered.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.FoldCode

open Finset

variable {M n p : ℕ} {Y T : ℕ → ℕ}

/-- The offset from the pivot, reduced to a single turn. -/
def phase (k : Fin n) (i : ℕ) := (389*i + 276*k.val) % 665

theorem phase_lt (k : Fin n) (i : ℕ) : phase k i < 665 :=
  Nat.mod_lt _ (by decide)

theorem phase_tick {k : Fin n} (a : Pivot M n Y T k) {i : ℕ} (hi : i < n) :
    tick M Y T i - tick M Y T k = (phase k i : ℤ) := by
  have b := a i hi
  unfold tick at b ⊢
  unfold phase
  omega

/-- An edge contributes one if its right endpoint has rank at least 389. -/
theorem phase_step (k : Fin n) (i : ℕ) :
    phase k i + 665 * (if 389 ≤ phase k (i+1) then 1 else 0) =
      phase k (i+1) + 276 := by
  unfold phase
  split <;> omega

private theorem telescope (k : Fin n) (m : ℕ) :
    phase k 0 + 665 * (∑ i ∈ range (m+1),
      if 0 < i ∧ 389 ≤ phase k i then 1 else 0) =
      phase k m + 276*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    simp only [Nat.succ_pos,true_and]
    have := phase_step k m
    omega

def ends (k : Fin n) : Finset (Fin n) :=
  univ.filter fun i => 0 < i.val ∧ 389 ≤ phase k i

theorem ends_card (k : Fin n) (h : 665*p ≤ 276*(n-1)) : p ≤ (ends k).card := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    have a := telescope k m
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      if 0 < i ∧ 389 ≤ phase k i then (1:ℕ) else 0),sum_boole,Nat.cast_id] at a
    have b := phase_lt k 0
    unfold ends
    omega

/-- The predecessor on a right endpoint. Its value at zero will not be used. -/
def prev (i : Fin n) : Fin n := ⟨i.val-1,by omega⟩

theorem ends_step {k i : Fin n} (s : i ∈ ends k) :
    phase k i = phase k (prev i) + 389 := by
  obtain ⟨l,r⟩ := (mem_filter.mp s).2
  have a := phase_step k (prev i)
  rw [show (prev i).val+1 = i.val by simp [prev,Nat.sub_add_cancel l],ite_eq_left r] at a
  omega

theorem ends_order {k i : Fin n} (s : i ∈ ends k)
    (r : Run Y T) (a : Pivot M n Y T k) :
    tier M (Y (prev i)) ≤ tier M (Y i) := by
  have u := phase_tick a (prev i).isLt
  have v := phase_tick a i.isLt
  have w := ends_step s
  have l := (mem_filter.mp s).2.1
  have e : (prev i).val + 1 = i.val := Nat.sub_add_cancel l
  have g := r.inc (show (prev i).val < i.val by omega)
  unfold tick at u v
  omega

/-- Record only the right endpoints. Their predecessors are all distinct
and none is a right endpoint. -/
structure Pairing (n p : ℕ) where
  right : Finset (Fin n)
  card : right.card = p
  inj : Set.InjOn (prev (n:=n)) ↑right
  sep : ∀ i ∈ right, prev i ∉ right

def Pairing.Ordered (P : Pairing n p) (f : Fin n → ℕ) :=
  ∀ i ∈ P.right, f (prev i) ≤ f i

/-- Choose the pairs before seeing the run, using only the pivot. -/
theorem pairing (k : Fin n) (h : 665*p ≤ 276*(n-1)) :
    ∃ P : Pairing n p, ∀ {M : ℕ} {Y T : ℕ → ℕ}, Run Y T → Pivot M n Y T k →
      P.Ordered (fun i => tier M (Y i)) := by
  obtain ⟨S,sub,c⟩ := exists_subset_card_eq (ends_card k h)
  have u : Set.InjOn (prev (n:=n)) ↑S := by
    intro i a j b e
    have l := (mem_filter.mp (sub a)).2.1
    have r := (mem_filter.mp (sub b)).2.1
    have f : i.val-1 = j.val-1 := congrArg Fin.val e
    omega
  have v (i : Fin n) (a : i ∈ S) (b : prev i ∈ S) : False := by
    have l := (mem_filter.mp (sub b)).2.2
    have m := ends_step (sub a)
    have r := phase_lt k i
    omega
  exact ⟨⟨S,c,u,v⟩,fun r a i b => ends_order (sub b) r a⟩

end ConjectureLab.Collatz.Returns.FoldCode
