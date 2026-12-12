module

public import ConjectureLab.CollatzCoreFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log

/-!
# Dyadic shell counts

One odd core contributes exactly ⌊(k - log₂ r)/2⌋ + 1 starts to
[2^k, 2^(k+1)) once k reaches the binary order of r. This gives
a linear bound in k for missing a fixed target, and an exact count
for the bounded starts in the event of unbounded reachability.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

theorem Core.pos {r : ℕ} (h : Core r) : 0 < r := by unfold Core at h; omega

theorem family_bounds (a b r : ℕ) :
    2 ^ (a + 2*b) * r ≤ family a b r ∧ family a b r < 2 ^ (a + 2*b) * (r+1) := by
  have e : 2 ^ (a + 2*b) = 2^a * 4^b := by rw [pow_add, pow_mul]; rfl
  have rel := liftOdd_formula b r
  have p : 0 < 4 ^ b := by positivity
  rw [family, e, Nat.mul_assoc, Nat.mul_assoc (2^a) (4^b) (r+1)]
  constructor
  · apply Nat.mul_le_mul_left
    linarith
  · apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    linarith

theorem family_order {r : ℕ} (hr : Core r) (a b : ℕ) :
    Nat.log 2 (family a b r) = a+2*b+Nat.log 2 r := by
  obtain ⟨l, u⟩ := family_bounds a b r
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [pow_add]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hr.pos.ne')) l
  · rw [Nat.add_assoc, pow_add]
    exact u.trans_le (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) r))

/-- The positive members of P with binary order k. -/
noncomputable def shell (P : ℕ → Prop) (k : ℕ) : Finset ℕ := by
  classical
  exact (range (2^(k+1))).filter (fun n => 0 < n ∧ Nat.log 2 n = k ∧ P n)

theorem mem_shell {P : ℕ → Prop} {k n : ℕ} :
    n ∈ shell P k ↔ 0 < n ∧ Nat.log 2 n = k ∧ P n := by
  classical
  unfold shell
  rw [mem_filter, mem_range, and_iff_right_of_imp]
  rintro ⟨_, rfl, _⟩
  exact Nat.lt_pow_succ_log_self (by decide) _

def width (k r : ℕ) : ℕ := if Nat.log 2 r ≤ k then (k-Nat.log 2 r)/2 + 1 else 0

def entries (k r : ℕ) : Finset ℕ :=
  (range (width k r)).image (fun b => family (k-Nat.log 2 r-2*b) b r)

theorem mem_entries {r n k : ℕ} (hr : Core r) :
    n ∈ entries k r ↔ Nat.log 2 n = k ∧ ∃ a b, n = family a b r := by
  unfold entries
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    rw [mem_range, width] at hb
    rw [family_order hr]
    exact ⟨by split at hb <;> omega, _, _, rfl⟩
  · rintro ⟨e, a, b, rfl⟩
    rw [family_order hr] at e
    apply mem_image.mpr
    exact ⟨b, by rw [mem_range, width]; split <;> omega,
      by rw [show k-Nat.log 2 r-2*b = a by omega]⟩

theorem entries_card {r : ℕ} (hr : Core r) (k : ℕ) : (entries k r).card = width k r := by
  unfold entries
  rw [card_image_iff.mpr, card_range]
  exact fun _ _ _ _ eq => (family_unique hr hr eq).2.1

theorem core_count {S : Finset ℕ} (hs : ∀ r ∈ S, Core r) (k : ℕ) :
    (S.biUnion (entries k)).card = ∑ r ∈ S, width k r := by
  rw [card_biUnion]
  · exact sum_congr rfl fun r hr => entries_card (hs r hr) k
  intro r hr s ht ne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  obtain ⟨_, a, b, eq⟩ := (mem_entries (hs r hr)).mp hn
  obtain ⟨_, c, d, e⟩ := (mem_entries (hs s ht)).mp hm
  exact ne (family_unique (hs r hr) (hs s ht) (eq.symm.trans e)).2.2

theorem safe_shell_count (bad : ¬ ForceBounded) :
    ∃ S : Finset ℕ, (∀ r ∈ S, Core r) ∧ ∀ k, (shell Safe k).card = ∑ r ∈ S, width k r := by
  obtain ⟨S, cores, spec⟩ := finite_families bad
  refine ⟨S, cores, fun k => ?_⟩
  rw [← core_count cores k]
  congr 1
  ext n
  rw [mem_shell, mem_biUnion]
  constructor
  · rintro ⟨pos, log, h⟩
    obtain ⟨r, hr, h⟩ := (spec n pos).mp h
    exact ⟨r, hr, (mem_entries (cores r hr)).mpr ⟨log, h⟩⟩
  · rintro ⟨r, hr, h⟩
    obtain ⟨log, a, b, rfl⟩ := (mem_entries (cores r hr)).mp h
    have pos := lt_of_lt_of_le (Nat.mul_pos (by positivity) (cores r hr).pos)
      (family_bounds a b r).1
    exact ⟨pos, log, (spec _ pos).mpr ⟨r, hr, a, b, rfl⟩⟩


theorem safe_one : Safe 1 := by
  have aux (t x y : ℕ) (h : Walk t x y) (hx : x ≤ 2) : y ≤ 2 := by
    induction t generalizing x with
    | zero => rw [Walk] at h; omega
    | succ t ih =>
      obtain ⟨z, step, path⟩ := h
      exact ih z path (by unfold Allowed at step; omega)
  exact ⟨2, fun y hy => by obtain ⟨t, h⟩ := hy; exact aux t 1 y h (by decide)⟩

theorem safe_shell_lower (k : ℕ) : k/2 + 1 ≤ (shell Safe k).card := by
  have hc : Core 1 := by decide
  have e : k/2 + 1 = (entries k 1).card := by rw [entries_card hc]; simp [width]
  rw [e]
  apply card_le_card
  intro n hn
  obtain ⟨log, a, b, rfl⟩ := (mem_entries hc).mp hn
  have pos := lt_of_lt_of_le (Nat.mul_pos (by positivity) hc.pos) (family_bounds a b 1).1
  exact mem_shell.mpr ⟨pos, log, (safe_family hc.1 a b).mpr safe_one⟩

theorem width_bound (S : Finset ℕ) (k : ℕ) :
    ∑ r ∈ S, width k r ≤ S.card * (k/2+1) := by
  calc
    _ ≤ ∑ _r ∈ S, (k/2+1) := sum_le_sum fun _ _ => by unfold width; split <;> omega
    _ = _ := by simp

/-- At most linearly many starts per binary order miss a fixed target.
This bound holds whether or not unbounded paths exist. -/
theorem misses_shell (m : ℕ) :
    ∃ C : ℕ, ∀ k, (shell (fun n => ¬ Visits n m) k).card ≤ C * (k/2+1) := by
  obtain ⟨N, hN⟩ := eventually_visits m
  let S := (range N).filter Core
  have hs : ∀ r ∈ S, Core r := fun _ h => (mem_filter.mp h).2
  refine ⟨S.card, fun k => ?_⟩
  apply le_trans _ (width_bound S k)
  rw [← core_count hs]
  apply card_le_card
  intro n hn
  obtain ⟨pos, log, miss⟩ := mem_shell.mp hn
  obtain ⟨a, b, r, hr, rfl⟩ := family_exists pos
  have small : r < N := by
    by_contra! hi
    exact miss ((family_visits a b r).trans (hN r hi hr))
  exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr small, hr⟩,
    (mem_entries hr).mpr ⟨log, a, b, rfl⟩⟩

theorem forceBounded_of_superlinear
    (many : ∀ C : ℕ, ∃ k, C * (k/2+1) < (shell Safe k).card) : ForceBounded := by
  by_contra bad
  obtain ⟨S, _, h⟩ := safe_shell_count bad
  obtain ⟨k, gt⟩ := many S.card
  rw [h] at gt
  exact (not_lt_of_ge (width_bound S k)) gt

end Choices
end ConjectureLab.Collatz
