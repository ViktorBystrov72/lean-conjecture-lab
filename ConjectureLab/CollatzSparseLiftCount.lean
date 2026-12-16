module

public import ConjectureLab.CollatzSparseLiftWeights
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From width events to distinct starts

Every successful exponent is the first run length of a primitive
source with the prescribed total. Counting their images avoids
any choice of representatives.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

open scoped Classical

def visible (n k A : ℕ) := (exactStarts n k).filter fun x => (jump x).ones ≤ A

theorem successes_sub (s q n k d t : ℕ) :
    successes k d t q s n ≤ ∑ i ∈ range ((d+t)*q), mark n k (s+i+1) := by
  induction q generalizing s with
  | zero => simp [successes]
  | succ q ih =>
    rw [successes,Nat.mul_succ,add_comm ((d+t)*q),sum_range_add]
    apply Nat.add_le_add
    · rw [sum_range_add]
      apply le_trans _ (Nat.le_add_left _ _)
      unfold wins
      exact le_of_eq (sum_congr rfl (fun i _ => by
        rw [show s+i+(d+1)=s+(d+i)+1 by omega]))
    apply (ih (s+(d+t))).trans
    exact le_of_eq (sum_congr rfl (fun i _ => by rw [add_assoc s (d+t) i]))

theorem marks_visible (room : s+w+2 ≤ n) :
    ∑ i ∈ range w, mark n k (s+i+1) ≤ (visible n k (s+w)).card := by
  let U := (range w).filter fun i => Good n k (s+i+1)
  have eq : ∑ i ∈ range w, mark n k (s+i+1) = U.card := by
    rw [card_eq_sum_ones]
    unfold U
    rw [sum_filter]
    rfl
  rw [eq]
  let f := fun x => (jump x).ones-(s+1)
  have incl : U ⊆ (visible n k (s+w)).image f := by
    intro i hi
    obtain ⟨lt,g⟩ := mem_filter.mp hi
    rw [mem_range] at lt
    obtain ⟨x,e⟩ := g.realize (by omega)
    have v := e.counted.2.2.1
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨e.mem,by omega⟩,by unfold f; omega⟩
  exact (card_le_card incl).trans card_image_le

theorem successes_visible (room : s+(d+t)*q+2 ≤ n) :
    successes k d t q s n ≤ (visible n k (s+(d+t)*q)).card :=
  (successes_sub _ _ _ _ _ _).trans (marks_visible room)

theorem interval_weight (q n : ℕ) (gap : 2^(k+4) < 3^d) (fit : 3^(t-1) ≤ 2^(k+2)) :
    ∑ i ∈ range (2*3^((d+t)*q)), 2^(q-successes k d t q 0 (n+i)) ≤
      2*(factor d t)^q := by
  rw [sum_grid]
  calc
    _ ≤ ∑ _i ∈ range 2, (factor d t)^q := by
      apply sum_le_sum
      intro i _
      have v := weighted q (n+i) 0 gap fit
      simpa only [samples,Frontier.period,pow_zero,mul_one,add_assoc n i] using v
    _ = _ := by simp

def bad (n N k A r : ℕ) :=
  (range N).filter fun i => (visible (n+i) k A).card ≤ r

theorem bad_weight (N r : ℕ) (room : (d+t)*q+2 ≤ n) :
    (bad n N k ((d+t)*q) r).card * 2^(q-r) ≤
      ∑ i ∈ range N, 2^(q-successes k d t q 0 (n+i)) := by
  calc
    _ = ∑ _i ∈ bad n N k ((d+t)*q) r, 2^(q-r) := by simp
    _ ≤ ∑ i ∈ bad n N k ((d+t)*q) r, 2^(q-successes k d t q 0 (n+i)) := by
      apply sum_le_sum
      intro i hi
      have v := (mem_filter.mp hi).2
      have b := successes_visible (q:=q) (s:=0) (d:=d) (k:=k) (t:=t) (n:=n+i) (by omega)
      rw [zero_add] at b
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)

theorem sparse_widths (r : ℕ) (room : (d+t)*q+2 ≤ n) (gap : 2^(k+4) < 3^d)
    (fit : 3^(t-1) ≤ 2^(k+2)) :
    (bad n (2*3^((d+t)*q)) k ((d+t)*q) r).card * 2^(q-r) ≤ 2*(factor d t)^q :=
  (bad_weight _ _ room).trans (interval_weight _ _ gap fit)

theorem covered_widths {N : ℕ} (r : ℕ) (room : (d+t)*q+2 ≤ n) (gap : 2^(k+4) < 3^d)
    (fit : 3^(t-1) ≤ 2^(k+2)) (cover : N ≤ (2*3^((d+t)*q))*b) :
    (bad n N k ((d+t)*q) r).card * 2^(q-r) ≤ b*(2*(factor d t)^q) := by
  let P := 2*3^((d+t)*q)
  let f := fun i => 2^(q-successes k d t q 0 (n+i))
  apply (bad_weight N r room).trans
  change ∑ i ∈ range N, f i ≤ _
  calc
    _ ≤ ∑ i ∈ range (P*b), f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono cover) (by intros; exact Nat.zero_le _)
    _ = ∑ j ∈ range b, ∑ i ∈ range P, f (i+P*j) := by rw [sum_grid,sum_comm]
    _ ≤ ∑ _j ∈ range b, 2*(factor d t)^q := by
      apply sum_le_sum
      intro j _
      have v := interval_weight q (n+P*j) gap fit
      unfold f
      simp_rw [← add_assoc n,add_right_comm n _ (P*j)]
      exact v
    _ = _ := by simp

theorem visible_best {A L : ℕ} (mem : x ∈ visible n k A) (low : 0 < L) (half : 2*L ≤ 2^n) :
    n+k < best L n := by
  obtain ⟨up,hi,_⟩ := mem_filter.mp (mem_filter.mp mem).1
  obtain ⟨a,c,e⟩ := mem_starts.mp (mem_filter.mp up).1
  obtain ⟨b,long,dv⟩ := e.long
  exact long.trans_le ((best_spec low n).2.2.1 (by omega) e.size e.run e.zeros dv)

theorem Good.best {L : ℕ} (g : Good n k a) (room : a+2 ≤ n) (low : 0 < L)
    (half : 2*L ≤ 2^n) : n+k < TwoRuns.best L n := by
  obtain ⟨x,e⟩ := g.realize room
  exact visible_best (A:=a) (x:=x) (mem_filter.mpr ⟨e.mem,e.counted.2.2.1.le⟩) low half

def short (n N k L : ℕ) :=
  (range N).filter fun i => best L (n+i) ≤ n+i+k

theorem sparse_short {N L : ℕ} (low : 0 < L) (half : 2*L ≤ 2^n)
    (room : (d+t)*q+2 ≤ n) (gap : 2^(k+4) < 3^d) (fit : 3^(t-1) ≤ 2^(k+2))
    (cover : N ≤ (2*3^((d+t)*q))*b) :
    (short n N k L).card * 2^q ≤ b*(2*(factor d t)^q) := by
  have sub : short n N k L ⊆ bad n N k ((d+t)*q) 0 := by
    intro i hi
    obtain ⟨lt,h⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨lt,?_⟩
    by_contra! pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact h.not_gt (visible_best hx low
      (half.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))
  exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
    (covered_widths 0 room gap fit cover)

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
