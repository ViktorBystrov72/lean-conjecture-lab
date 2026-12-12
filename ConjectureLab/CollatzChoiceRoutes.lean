module

public import ConjectureLab.CollatzChoiceCount
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Interleaving arbitrary ternary deletions

A deletion after a rise cancels the ternary digit just appended. It
commutes past a binary deletion. Thus all remaining ternary deletions
can be applied at the start. We keep the number of binary steps fixed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Finset

inductive Route : ℕ → ℕ → ℕ → Prop
  | start (n : ℕ) : Route 0 n n
  | binary {t n x y : ℕ} : Route t n x → Allowed x y → Route (t+1) n y
  | ternary {t n x : ℕ} : Route t n x → Route t n (x/3)

theorem route_append {s t n x y : ℕ} (first : Route s n x) (tail : Route t x y) :
    Route (s+t) n y := by
  induction tail with
  | start _ => exact first
  | binary _ step ih => exact .binary (ih first) step
  | ternary _ ih => exact .ternary (ih first)

theorem Walk.route {t n x : ℕ} (h : Walk t n x) : Route t n x := by
  induction t generalizing n with
  | zero => rw [Walk] at h; rw [h]; exact .start _
  | succ t ih =>
    obtain ⟨z, step, tail⟩ := h
    rw [Nat.add_comm t 1]
    exact route_append (.binary (.start _) step) (ih tail)

theorem Walk.drop_three {t n y : ℕ} (h : Walk t n y) :
    Walk t n (y/3) ∨ Walk t (n/3) (y/3) := by
  induction t generalizing n with
  | zero => rw [Walk] at h; rw [h]; exact .inr rfl
  | succ t ih =>
    obtain ⟨z, step, tail⟩ := h
    rcases ih tail with same | drop
    · exact .inl ⟨z, step, same⟩
    rcases step with rfl | ⟨odd, rfl⟩
    · exact .inr ⟨_, .inl (by omega), drop⟩
    · exact .inl ⟨_, .inl (by omega), drop⟩

theorem Route.normal {t n y : ℕ} (h : Route t n y) :
    ∃ j : ℕ, Walk t (n / 3 ^ j) y := by
  induction h with
  | start n => exact ⟨0, by simp [Walk]⟩
  | binary _ step ih =>
    obtain ⟨j, path⟩ := ih
    exact ⟨j, path.append (t := 1) ⟨_, step, rfl⟩⟩
  | ternary _ ih =>
    obtain ⟨j, path⟩ := ih
    rcases path.drop_three with same | drop
    · exact ⟨j, same⟩
    · exact ⟨j+1, by rwa [pow_succ, ← Nat.div_div_eq_div_mul]⟩

theorem Route.prepend_three (j t n y : ℕ) (h : Walk t (n / 3 ^ j) y) :
    Route t n y := by
  have cut (k : ℕ) : Route 0 n (n / 3 ^ k) := by
    induction k with
    | zero => simpa using Route.start n
    | succ k ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact .ternary ih
  simpa using route_append (cut j) h.route

theorem route_iff (t n y : ℕ) :
    Route t n y ↔ ∃ j : ℕ, Walk t (n / 3 ^ j) y :=
  ⟨Route.normal, fun ⟨j, h⟩ => Route.prepend_three j t n y h⟩

theorem rises_le (w : List Letter) : rises w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [rises, List.length_cons, Nat.add_comm (bit _)]
    exact Nat.add_le_add ih (by cases a <;> decide)

theorem Walk.short_start {t n y : ℕ} (h : Walk t n y) (small : n < 2 ^ t) :
    y < 3 ^ t := by
  obtain ⟨w, len, _, bound⟩ := h.encode
  have lt := bound 1 (by simpa using small)
  rw [Nat.mul_one] at lt
  exact lt.trans_le (Nat.pow_le_pow_right (by decide) ((rises_le w).trans len.le))


/-- The middle binary block is tested after j ternary deletions. -/
noncomputable def lifted (t a b j : ℕ) : Finset ℕ :=
  (((range (3 ^ (b-j)) ×ˢ residues t a) ×ˢ range (3 ^ j))).image fun z =>
    3 ^ j * (2 ^ t * z.1.1 + z.1.2) + z.2

theorem mem_lifted {t a b j n : ℕ} (small : n < 2 ^ t * 3 ^ b)
    (le : j ≤ b) (hit : n / 3 ^ j % 2 ^ t ∈ residues t a) :
    n ∈ lifted t a b j := by
  have bound : n / 3 ^ j / 2 ^ t < 3 ^ (b-j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.div_lt_iff_lt_mul (by positivity),
      Nat.mul_comm (3 ^ (b-j)), Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel le]
    exact small
  refine mem_image.mpr ⟨((n / 3 ^ j / 2 ^ t, n / 3 ^ j % 2 ^ t), n % 3 ^ j),
    mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr bound, hit⟩,
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩, ?_⟩
  simp only [Nat.div_add_mod]

theorem card_lifted {t a b j : ℕ} (le : j ≤ b) :
    (lifted t a b j).card ≤ 3 ^ b * (residues t a).card := by
  apply card_image_le.trans
  rw [card_product, card_product, card_range, card_range, Nat.mul_right_comm, ← pow_add,
    Nat.sub_add_cancel le]

noncomputable def exceptions (t a b : ℕ) : Finset ℕ :=
  (range b).biUnion (lifted t a b)

theorem card_exceptions (t a b : ℕ) :
    (exceptions t a b).card ≤ b * (3 ^ b * (residues t a).card) := by
  unfold exceptions
  apply card_biUnion_le.trans
  apply le_trans (sum_le_sum fun j hj => card_lifted (t := t) (a := a) (mem_range.mp hj).le)
  simp

/-- The binary clock t ignores the number and positions of all ternary
deletions. Large initial deletions already suffice for the desired bound. -/
theorem Route.exception {t a b n y : ℕ} (path : Route t n y) (split : a+b = t)
    (small : n < 2 ^ t * 3 ^ b) (large : 3 ^ t ≤ y) :
    n ∈ exceptions t a b := by
  obtain ⟨j, h⟩ := path.normal
  by_cases lt : j < b
  · apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr lt, mem_lifted small lt.le ?_⟩
    apply h.exception (q := 3 ^ b)
    · exact (Nat.div_le_self _ _).trans_lt small
    · rwa [← pow_add, split]
  · have less : n / 3 ^ j < 2 ^ t := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact small.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (not_lt_of_ge large (h.short_start less)).elim


/-- The cost of all possible initial ternary deletions is a linear
factor in j. The ratio of the endpoint cap to the block length is
at most (91/100)^j. -/
theorem mixed_block (j : ℕ) :
    ∃ E : Finset ℕ,
      E.card * 8 ^ j ≤ (74*j) * (2 ^ (100*j) * 3 ^ (37*j)) * 7 ^ j ∧
      ∀ n < 2 ^ (100*j) * 3 ^ (37*j), n ∉ E →
        ∀ y, Route (100*j) n y → y < 3 ^ (100*j) := by
  refine ⟨exceptions (100*j) (63*j) (37*j), ?_, fun n small out y path => ?_⟩
  · apply (Nat.mul_le_mul_right _ (card_exceptions _ _ _)).trans
    have h := Nat.mul_le_mul_left (37*j * 3 ^ (37*j)) (residue_power j)
    convert h using 1 <;> ring
  · by_contra! big
    exact out (path.exception (by omega) small big)

theorem mixed_decay (j : ℕ) : 3 ^ (100*j) * 100 ^ j ≤
    (2 ^ (100*j) * 3 ^ (37*j)) * 91 ^ j := by
  have h := Nat.mul_le_mul_right (3 ^ (37*j)) (target_decay j)
  rw [show 100*j = 63*j+37*j by omega, pow_add]
  rw [show 100*j = 63*j+37*j by omega] at h
  convert h using 1 <;> ring

end Choices
end ConjectureLab.Collatz
