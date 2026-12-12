module

public import ConjectureLab.CollatzEscape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform counting bound for disjoint Collatz orbits

Iterate the low part of the parity compression estimate. The successor
is required to stay in the set and be injective there. The set can
contain arbitrarily many disjoint cycles and one-sided infinite orbits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

structure Track (S : Set ℕ) : Prop where
  next : Set.MapsTo shortcut S S
  inj : Set.InjOn shortcut S

theorem Track.iterate {S : Set ℕ} (h : Track S) (k : ℕ) :
    Set.MapsTo (orbit shortcut k) S S ∧ Set.InjOn (orbit shortcut k) S := by
  induction k with
  | zero => exact ⟨fun _ hx => hx, fun _ _ _ _ e => e⟩
  | succ k ih =>
    exact ⟨fun _ hx => ih.1 (h.next hx),
      fun _ hx _ hy e => h.inj hx hy (ih.2 (h.next hx) (h.next hy) e)⟩

private def level (k : ℕ) := 63*k/100

private theorem level_low (k : ℕ) : 3^level k ≤ 2^k := by
  have first := Nat.pow_le_pow_left (by decide +kernel : 3^63 ≤ 2^100) k
  rw [← pow_mul, ← pow_mul] at first
  have le : level k * 100 ≤ 63*k := Nat.div_mul_le_self _ _
  by_contra! gt
  have p := Nat.pow_lt_pow_left gt (by decide : 100 ≠ 0)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k 100] at p
  exact not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by decide) le) first) p

private theorem level_high (k : ℕ) : 50^k*3^k ≤ 97^k*2^(level k+1) := by
  have first := Nat.pow_le_pow_left (by decide +kernel : 50^100*3^100 ≤ 97^100*2^63) k
  rw [mul_pow, mul_pow] at first
  simp only [← pow_mul] at first
  have le : 63*k ≤ (level k+1)*100 := by unfold level; omega
  by_contra! gt
  have p := Nat.pow_lt_pow_left gt (by decide : 100 ≠ 0)
  simp only [mul_pow, ← pow_mul, Nat.mul_comm k 100] at p
  exact not_lt_of_ge (first.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))) p

private theorem heavy {s : Finset ℕ} {k : ℕ}
    (small : ∀ x ∈ s, x < 2^(k+1)) (high : ∀ x ∈ s, level k < oddSteps (k+1) x) :
    50^k*s.card ≤ 3*97^k := by
  have w : 2^(level k+1)*s.card ≤ 3^(k+1) := by
    rw [← parity_weight_sum]
    calc
      _ = ∑ _x ∈ s, 2^(level k+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ s, 2^oddSteps (k+1) x :=
        sum_le_sum fun x hx => Nat.pow_le_pow_right (by decide) (high x hx)
      _ ≤ _ := sum_le_sum_of_subset fun x hx => mem_range.mpr (small x hx)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(level k+1))
  rw [pow_succ' 3] at w
  linarith only [Nat.mul_le_mul_left (50^k) w, level_high k]

/-- At scale k+1 the images of light inputs already fit at scale k.
Only heavy inputs need to be charged to parity words afresh. -/
theorem Track.count {S : Set ℕ} (h : Track S) (k : ℕ)
    {s : Finset ℕ} (sub : ↑s ⊆ S) (small : ∀ x ∈ s, x < 2^k) :
    50^k*s.card ≤ 4*97^k := by
  induction k generalizing s with
  | zero =>
    have b := card_le_card (show s ⊆ range 1 from fun _ hx =>
      mem_range.mpr (small _ hx))
    simpa using le_trans b (by decide : (range 1).card ≤ 4)
  | succ k ih =>
    let p := fun x => oddSteps (k+1) x ≤ level k
    let q := s.filter p
    have light : 50^k*q.card ≤ 4*97^k := by
      have incl : ↑q ⊆ S := fun _ hx => sub (mem_filter.mp hx).1
      have b : ↑(q.image (orbit shortcut (k+1))) ⊆ S := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        exact (h.iterate _).1 (incl hy)
      rw [← card_image_of_injOn ((h.iterate (k+1)).2.mono incl)]
      apply ih b
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨mem, le⟩ := mem_filter.mp hy
      have bound := shortcut_block_lt (s := k+1) (v := 1) (m := y) (by simpa using small y mem)
      rw [Nat.mul_one] at bound
      exact bound.trans_le ((Nat.pow_le_pow_right (by decide) le).trans (level_low k))
    have hard := heavy (k := k) (s := s.filter (fun x => ¬ p x))
      (fun x hx => small x (mem_filter.mp hx).1) (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
    rw [← card_filter_add_card_filter_not (s := s) p, pow_succ, pow_succ]
    unfold q at light
    linarith only [light, hard, Nat.zero_le (97^k)]


private theorem Track.shell {S : Set ℕ} (h : Track S) {k : ℕ} {s : Finset ℕ}
    (sub : ↑s ⊆ S) (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+1)) :
    ∑ x ∈ s, 1 / ((x : ℝ) + 1) ≤ 8 * (97/100 : ℝ)^k := by
  have b : (50 : ℝ)^(k+1)*s.card ≤ 4*97^(k+1) := by exact_mod_cast h.count _ sub hi
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℝ) / 2^k := by
      apply sum_le_sum
      intro x hx
      have le : (2 : ℝ)^k ≤ x := by exact_mod_cast lo x hx
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (s.card : ℝ) / 2^k := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
        show (100 : ℝ) = 50 * 2 by norm_num, mul_pow]
      rw [pow_succ, pow_succ] at b
      have small : (s.card : ℝ)*50^k ≤ 8*97^k := by
        linarith only [b, show 0 ≤ (97 : ℝ)^k by positivity]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right small (by positivity)

private theorem Track.window {S : Set ℕ} (h : Track S) (r k : ℕ) {s : Finset ℕ}
    (sub : ↑s ⊆ S) (lo : ∀ x ∈ s, 2^k ≤ x) (hi : ∀ x ∈ s, x < 2^(k+r)) :
    ∑ x ∈ s, 1 / ((x : ℝ) + 1) ≤ 267 * (97/100 : ℝ)^k := by
  induction r generalizing k s with
  | zero =>
    have empty : s = ∅ := eq_empty_of_forall_notMem fun x hx =>
      (not_lt_of_ge (lo x hx)) (hi x hx)
    rw [empty, sum_empty]
    positivity
  | succ r ih =>
    let p := fun x => x < 2^(k+1)
    rw [← sum_filter_add_sum_filter_not s p]
    have first := h.shell (k := k) (s := s.filter p)
      (fun _ hx => sub (mem_filter.mp hx).1) (fun x hx => lo x (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)
    have rest := ih (k+1) (s := s.filter (fun x => ¬ p x))
      (fun _ hx => sub (mem_filter.mp hx).1) (fun _ hx => le_of_not_gt (mem_filter.mp hx).2)
      (fun x hx => by rw [show k+1+r = k+(r+1) by omega]; exact hi x (mem_filter.mp hx).1)
    apply le_trans (add_le_add first rest)
    rw [pow_succ]
    linarith only [show 0 ≤ (97/100 : ℝ)^k by positivity]

theorem Track.cost {S : Set ℕ} (h : Track S) (k : ℕ) {s : Finset ℕ}
    (sub : ↑s ⊆ S) (lo : ∀ x ∈ s, 2^k ≤ x) :
    ∑ x ∈ s, 1 / ((x : ℝ) + 1) ≤ 267 * (97/100 : ℝ)^k := by
  apply h.window (s.sup id) k sub lo
  intro x hx
  have le : x ≤ s.sup id := le_sup (f := id) hx
  exact Nat.lt_of_le_of_lt (le.trans (Nat.le_add_left _ _)) Nat.lt_two_pow_self

end Periods
end ConjectureLab.Collatz
