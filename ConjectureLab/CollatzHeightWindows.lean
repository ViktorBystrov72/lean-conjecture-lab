module

public import ConjectureLab.CollatzHeightWords
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Total level forced by distinct windows

Charge every window of n odd inputs to the full list. One point
above the ceiling can spoil at most n windows. The remaining windows
have a lower bound on their total level by counting the windows of
mass at most b for every b < u and adding the deficits.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset

variable {M n d : ℕ} {Y T : ℕ → ℕ}

theorem level_budget (S : Finset ℕ) (f cap : ℕ → ℕ)
    (h : ∀ b, (S.filter fun i => f i ≤ b).card ≤ cap b) (u : ℕ) :
    u*S.card ≤ (∑ b ∈ range u, cap b) + ∑ i ∈ S, f i := by
  suffices t : u*S.card ≤ (∑ b ∈ range u, cap b) + ∑ i ∈ S, min u (f i) from
    t.trans (Nat.add_le_add_left (sum_le_sum fun i _ => min_le_right _ _) _)
  induction u with
  | zero => simp
  | succ u ih =>
    have a (i : ℕ) (_ : i ∈ S) :
        min u (f i) + 1 = (if f i ≤ u then 1 else 0) + min (u+1) (f i) := by
      split <;> omega
    have b := sum_congr rfl a
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_boole] at b
    simp only [Nat.cast_id] at b
    rw [sum_range_succ,Nat.succ_mul]
    have := h u
    omega

theorem total_window_mass (f : ℕ → ℕ) (n d : ℕ) :
    ∑ i ∈ range (d+1-n), (∑ j ∈ range n, f (i+j)) ≤ n * ∑ i ∈ range d, f i := by
  rw [sum_comm]
  have bound (j : ℕ) (l : j ∈ range n) :
      ∑ i ∈ range (d+1-n), f (i+j) ≤ ∑ i ∈ range d, f i := by
    have v := mem_range.mp l
    by_cases empty : d+1 ≤ n
    · simp only [Nat.sub_eq_zero_of_le empty,range_zero,sum_empty,Nat.zero_le]
    have w := sum_le_sum_of_subset (f:=f)
      (range_mono (show j+(d+1-n) ≤ d by omega))
    rw [sum_range_add] at w
    simp_rw [Nat.add_comm _ j]
    exact (Nat.le_add_left _ _).trans w
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using sum_le_sum bound

def clearWindows (M : ℕ) (Y : ℕ → ℕ) (n d : ℕ) :=
  (range (d+1-n)).filter fun i => ∀ j < n, Y (i+j) ≤ M

theorem clear_count (M : ℕ) (Y : ℕ → ℕ) (n d : ℕ) :
    d+1-n ≤ (clearWindows M Y n d).card + n*(exceed M Y d).card := by
  let P := fun i => ∀ j < n, Y (i+j) ≤ M
  let B := (range (d+1-n)).filter (fun i => ¬P i)
  have cover : B ⊆ ((exceed M Y d) ×ˢ range n).image (fun q => q.1-q.2) := by
    intro i hi
    obtain ⟨u,g⟩ := mem_filter.mp hi
    have v := mem_range.mp u
    unfold P at g
    push Not at g
    obtain ⟨j,l,q⟩ := g
    exact mem_image.mpr ⟨(i+j,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩,mem_range.mpr l⟩,Nat.add_sub_cancel _ _⟩
  have bad := (card_le_card cover).trans card_image_le
  rw [card_product,card_range,Nat.mul_comm] at bad
  have total : (clearWindows M Y n d).card + B.card = d+1-n :=
    (card_filter_add_card_filter_not P).trans (card_range _)
  exact total.ge.trans (Nat.add_le_add_left bad _)

theorem window_bound (cap : ℕ → ℕ)
    (h : ∀ b, ((clearWindows M Y n d).filter fun i =>
        tierSum M (fun j => Y (i+j)) n ≤ b).card ≤ cap b) (u : ℕ) :
    u*(d+1-n) ≤ (∑ b ∈ range u, cap b) + n*tierSum M Y d + u*n*(exceed M Y d).card := by
  let f := fun i => tierSum M (fun j => Y (i+j)) n
  have budget := level_budget (clearWindows M Y n d) f cap h u
  have bound : ∑ i ∈ clearWindows M Y n d, f i ≤ n*tierSum M Y d :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans
      (total_window_mass (fun i => tier M (Y i)) n d)
  have g := Nat.mul_le_mul_left u (clear_count M Y n d)
  rw [Nat.mul_add,← Nat.mul_assoc] at g
  omega

theorem Run.level_windows (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < n) (l : n ≤ 665) (z : M ≤ 4*3^(n-1)) (unique : Set.InjOn Y (range d))
    (u : ℕ) :
    u*(d+1-n) ≤ n*(n+u).choose (n+1) + n*tierSum M Y d + u*n*(exceed M Y d).card := by
  have bound (b : ℕ) : ((clearWindows M Y n d).filter fun i =>
      tierSum M (fun j => Y (i+j)) n ≤ b).card ≤ n*(b+n).choose n := by
    rw [Nat.add_comm b n,Nat.choose_symm_of_eq_add (show n+b=n+b by rfl)]
    apply r.word_count h p l z
    · apply unique.mono
      intro i hi
      have := mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1
      exact mem_range.mpr (by omega)
    · exact fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2
    exact fun _ hi => (mem_filter.mp hi).2
  cases u with
  | zero => simp
  | succ u =>
    have f := window_bound (fun b => n*(b+n).choose n) bound (u+1)
    rw [← mul_sum,Nat.sum_range_add_choose,show u+n+1 = n+(u+1) by omega] at f
    exact f

end ConjectureLab.Collatz.Returns
