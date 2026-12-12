module

public import ConjectureLab.CollatzChoiceDescent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Packing paths with optional deletions

A partial injective choice of successors allows disjoint cycles, rays
and paths that stop at a prescribed set of endpoints. We bound the
number of occupied vertices below a cutoff. Both deletions are allowed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

/-- The step function is needed only on S outside the terminal set. -/
structure Packing (S : Set ℕ) (ends : Finset ℕ) (f : ℕ → ℕ) : Prop where
  stays : ∀ x ∈ S, x ∉ ends → f x ∈ S
  legal : ∀ x ∈ S, x ∉ ends → Allowed x (f x) ∨ f x = x/3
  unique : Set.InjOn f (S \ (ends : Set ℕ))

/-- The number of vertices that can be charged to a given set
in at most l steps is bounded by l+1 times its size. -/
theorem Packing.charged {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ} (h : Packing S ends f)
    (B : Finset ℕ) (incl : ends ⊆ B) {s : Finset ℕ} (sub : ↑s ⊆ S)
    (l : ℕ) (hit : ∀ x ∈ s, ∃ i ≤ l, f^[i] x ∈ B) : s.card ≤ (l+1)*B.card := by
  classical
  induction l generalizing s with
  | zero =>
    rw [zero_add, one_mul]
    apply card_le_card
    intro x hx
    obtain ⟨i, hi, now⟩ := hit x hx
    rwa [Nat.eq_zero_of_le_zero hi, Function.iterate_zero_apply] at now
  | succ l ih =>
    let p := fun x => x ∈ B
    have small : (s.filter p).card ≤ B.card :=
      card_le_card fun _ hx => (mem_filter.mp hx).2
    let r := s.filter (fun x => ¬ p x)
    have ok : ↑r ⊆ (S \ (ends : Set ℕ)) := by
      intro x hx
      obtain ⟨old, out⟩ := mem_filter.mp hx
      exact ⟨sub old, fun e => out (incl e)⟩
    have remain : ↑(r.image f) ⊆ S := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact h.stays _ (ok hy).1 (ok hy).2
    have next : (r.image f).card ≤ (l+1)*B.card := by
      apply ih remain
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      obtain ⟨old, out⟩ := mem_filter.mp hy
      obtain ⟨i, hi, stop⟩ := hit y old
      cases i with
      | zero => exact (out stop).elim
      | succ i => exact ⟨i, by omega, stop⟩
    rw [card_image_of_injOn (h.unique.mono ok)] at next
    rw [← card_filter_add_card_filter_not (s := s) p, Nat.succ_mul]
    change (s.filter p).card + r.card ≤ _
    omega

/-- A positive walk of 3k steps from below 2^k has time for at least k
binary moves. The factor 6 accounts for the growth of a binary move
relative to a ternary deletion. -/
theorem reaches_binary_clock {B n k : ℕ} (small : n < 2^k) (pos : 0 < B)
    (f : ℕ → ℕ) (steps : ∀ i < 3*k,
      Allowed (f^[i] n) (f^[i+1] n) ∨ f^[i+1] n = (f^[i] n)/3)
    (high : ∀ i ≤ 3*k, B ≤ f^[i] n) : ∃ y, Above B k n y := by
  by_contra none
  have less {t y : ℕ} (p : Above B t n y) (le : t ≤ k) : t < k := by
    exact lt_of_le_of_ne le (fun eq => none ⟨y, eq ▸ p⟩)
  have segment (l : ℕ) (hl : l ≤ 3*k) :
      ∃ t < k, Above B t n (f^[l] n) ∧ 3^l * (f^[l] n) ≤ 6^t*n := by
    induction l with
    | zero =>
      have path : Above B 0 n n := .start n (high 0 (Nat.zero_le _))
      exact ⟨0, less path (Nat.zero_le _), path, by simp⟩
    | succ l ih =>
      obtain ⟨t, ht, path, weight⟩ := ih (by omega)
      rcases steps l hl with edge | drop
      · have ext := Above.binary path edge (high _ hl)
        have cost : f^[l+1] n ≤ 2*(f^[l] n) := by unfold Allowed at edge; omega
        refine ⟨t+1, less ext ht, ext, ?_⟩
        rw [pow_succ, pow_succ]
        have := Nat.mul_le_mul_left (3^l) cost
        linarith only [weight, this]
      · have low : B ≤ f^[l] n / 3 := by rw [← drop]; exact high _ hl
        refine ⟨t, ht, by rw [drop]; exact .ternary path low, ?_⟩
        rw [pow_succ, Nat.mul_assoc, drop]
        exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans weight
  obtain ⟨t, ht, _, bound⟩ := segment _ le_rfl
  have lo := Nat.le_mul_of_pos_right (3^(3*k)) (pos.trans_le (high (3*k) le_rfl))
  have hi := Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < 6^t)
  have contradiction := (lo.trans bound).trans_lt (hi.trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht.le)))
  rw [pow_mul, ← mul_pow] at contradiction
  exact (not_lt_of_ge (Nat.pow_le_pow_left (by decide : 6*2 ≤ 3^3) k)) contradiction


theorem Packing.bound {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ} (h : Packing S ends f)
    {s : Finset ℕ} (sub : ↑s ⊆ S) {k : ℕ} (small : ∀ x ∈ s, x < 2^k) (a : ℕ) :
    s.card ≤ (cover k a).card + (3*k+1)*(3^a + ends.card) := by
  classical
  let B := range (3^a) ∪ ends
  have incl : ends ⊆ B := subset_union_right
  let p := fun x => x ∈ cover k a
  have heavy : (s.filter p).card ≤ (cover k a).card :=
    card_le_card fun _ hx => (mem_filter.mp hx).2
  rw [← card_filter_add_card_filter_not (s := s) p]
  apply Nat.add_le_add heavy
  have cost : B.card ≤ 3^a + ends.card :=
    (card_union_le _ _).trans (by rw [card_range])
  apply le_trans _ (Nat.mul_le_mul_left _ cost)
  apply h.charged B incl (show ↑(s.filter fun x => ¬p x) ⊆ S from
    fun _ hx => sub (mem_filter.mp hx).1)
  intro x hx
  obtain ⟨old, out⟩ := mem_filter.mp hx
  by_contra! no
  have live (i : ℕ) (hi : i ≤ 3*k) : f^[i] x ∉ ends := fun hx => no i hi (incl hx)
  have below (i : ℕ) (hi : i ≤ 3*k) : 3^a ≤ f^[i] x := by
    exact le_of_not_gt fun lt => no i hi (mem_union_left _ (mem_range.mpr lt))
  have atS (i : ℕ) (hi : i ≤ 3*k) : f^[i] x ∈ S := by
    induction i with
    | zero => exact sub old
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact h.stays _ (ih (by omega)) (live i (by omega))
  have next (i : ℕ) (hi : i < 3*k) :
      Allowed (f^[i] x) (f^[i+1] x) ∨ f^[i+1] x = (f^[i] x)/3 := by
    rw [Function.iterate_succ_apply']
    exact h.legal _ (atS i hi.le) (live i hi.le)
  obtain ⟨_, path⟩ := reaches_binary_clock (small x old) (by positivity) f next below
  exact out (path.exception (small x old))


def packingLevel (k : ℕ) := 17*k/27

private theorem scale_small (k : ℕ) : 720^k * 3^packingLevel k ≤ 1438^k := by
  have first := Nat.pow_le_pow_left
    (by decide +kernel : 720^27*3^17 ≤ 1438^27) k
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at first
  have le : packingLevel k * 27 ≤ 17*k := Nat.div_mul_le_self _ _
  by_contra! lt
  have p := Nat.pow_lt_pow_left lt (by decide : 27 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k 27] at p
  exact not_lt_of_ge first (p.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)))

private theorem scale_large (k : ℕ) :
    720^k * 309^k ≤ 100^k * 1438^k * 2^(packingLevel k+1) := by
  have first := Nat.pow_le_pow_left
    (by decide +kernel : 720^27 * 309^27 ≤ 100^27 * 1438^27 * 2^17) k
  rw [mul_pow, mul_pow, mul_pow] at first
  simp only [← pow_mul] at first
  have le : 17*k ≤ (packingLevel k+1)*27 := by unfold packingLevel; omega
  by_contra! lt
  have p := Nat.pow_lt_pow_left lt (by decide : 27 ≠ 0)
  simp only [mul_pow, ← pow_mul, Nat.mul_comm k 27] at p
  exact not_lt_of_ge (first.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))) p

theorem packing_cover (k : ℕ) : 720^k * (cover k (packingLevel k)).card ≤ 72 * 1438^k := by
  have e := Nat.mul_le_mul_left (720^k) (barrier_bound k (packingLevel k))
  have h := Nat.mul_le_mul_left 36 (scale_large k)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 100^k * 2^packingLevel k)
  rw [pow_succ] at h
  linarith only [e, h]

/-- The endpoint penalty is separate from the power saving. -/
theorem Packing.power_bound {S : Set ℕ} {ends : Finset ℕ} {f : ℕ → ℕ}
    (h : Packing S ends f) {s : Finset ℕ} (sub : ↑s ⊆ S) {k : ℕ}
    (small : ∀ x ∈ s, x < 2^k) :
    720^k*s.card ≤ (3*k+73)*1438^k + 720^k*((3*k+1)*ends.card) := by
  have cut := Nat.mul_le_mul_left (720^k) (h.bound sub small (packingLevel k))
  have low := Nat.mul_le_mul_left (3*k+1) (scale_small k)
  linarith only [cut, low, packing_cover k]

end Choices
end ConjectureLab.Collatz
