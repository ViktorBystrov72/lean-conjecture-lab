module

public import ConjectureLab.CollatzProductLCM
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds on local product multiplicities and moments

The counting argument permits repetitions within either tuple. It works
for every factor count, with explicit constants independent of the
locations of the intervening even steps.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Products
open Finset

/-- All ordered lists of length `k`, with repetitions. -/
def tuples (A : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (A ×ˢ tuples A k).image (fun p => p.1 :: p.2)

theorem tuples_card (A : Finset ℕ) (k : ℕ) : (tuples A k).card = A.card^k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, card_image_of_injective, card_product, ih, pow_succ, Nat.mul_comm]
    rintro ⟨a, l⟩ ⟨b, r⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    rfl

theorem mem_tuples {A : Finset ℕ} {l : List ℕ} {k : ℕ} :
    l ∈ tuples A k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ A := by
  induction k generalizing l with
  | zero => cases l <;> simp [tuples]
  | succ k ih =>
    cases l with
    | nil => simp [tuples]
    | cons x l => simp [tuples, ih, and_comm, and_left_comm, and_assoc]

def representations (A : Finset ℕ) (k P : ℕ) :=
  (tuples A k).filter (fun l => l.prod = P)

theorem mem_representations {A : Finset ℕ} {k P : ℕ} {l : List ℕ} :
    l ∈ representations A k P ↔
      (l.length = k ∧ ∀ x ∈ l, x ∈ A) ∧ l.prod = P := by
  rw [representations, mem_filter, mem_tuples]

def insertAt (x i : ℕ) (l : List ℕ) : List ℕ := l.take i ++ x :: l.drop i

/-- Delete a largest entry and retain its position. -/
theorem split_largest {A : Finset ℕ} {k P : ℕ} (pos : ∀ x ∈ A, 0 < x) :
    representations A (k+1) P ⊆
      (candidates A P (k+1)).biUnion (fun x => (range (k+1)).biUnion
        (fun i => (representations A k (P/x)).image (insertAt x i))) := by
  intro l hl
  obtain ⟨⟨len, sub⟩, eq⟩ := mem_representations.mp hl
  have ne : l.toFinset.Nonempty := by
    obtain ⟨x, h⟩ := l.exists_mem_of_ne_nil (List.length_pos_iff.mp (by omega))
    exact ⟨x, List.mem_toFinset.mpr h⟩
  obtain ⟨x, hx, max⟩ : ∃ x ∈ l, ∀ a ∈ l, a ≤ x :=
    ⟨_, List.mem_toFinset.mp (l.toFinset.max'_mem ne),
      fun a ha => l.toFinset.le_max' a (List.mem_toFinset.mpr ha)⟩
  have bound : P ≤ x^(k+1) := by
    rw [← eq, ← len]
    exact l.prod_le_pow_length _ max
  have ha := sub x hx
  obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hx
  have peq : P = x * (p ++ q).prod := by
    rw [← eq, List.prod_append, List.prod_cons, List.prod_append]
    ring
  simp only [List.length_append, List.length_cons] at len
  refine mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨ha, ⟨_, peq⟩, bound⟩,
    mem_biUnion.mpr ⟨p.length, mem_range.mpr (by omega), mem_image.mpr ⟨p ++ q, ?_, ?_⟩⟩⟩
  · apply mem_representations.mpr
    refine ⟨⟨by rw [List.length_append]; omega, fun a h => sub a ?_⟩,
      (Nat.div_eq_of_eq_mul_right (pos x ha) peq).symm⟩
    exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (List.mem_cons_of_mem _))
  · rw [insertAt, List.take_left, List.drop_left]

def allowance (k : ℕ) := 8^k * k.factorial^3

theorem Separated.multiplicity {A : Finset ℕ} {B : ℕ} (sep : Separated B A)
    (pb : 0 < B) (k : ℕ) (big : ∀ x ∈ A, 1 < x ∧ B^(4*k) ≤ x) (P : ℕ) :
    (representations A k P).card ≤ allowance k := by
  induction k generalizing P with
  | zero =>
    apply (card_filter_le _ _).trans
    simp [tuples_card, allowance]
  | succ k ih =>
    have pa : ∀ x ∈ A, 0 < x := fun x hx => Nat.lt_trans (by decide) (big x hx).1
    rcases (representations A (k+1) P).eq_empty_or_nonempty with e | ne
    · simp [e]
    obtain ⟨l, hl⟩ := ne
    obtain ⟨⟨_, sub⟩, eq⟩ := mem_representations.mp hl
    have pp : 0 < P := eq ▸ (List.prod_pos (fun a h => pa a (sub a h)) : 0 < l.prod)
    have smaller : ∀ x ∈ A, 1 < x ∧ B^(4*k) ≤ x := fun x hx =>
      ⟨(big x hx).1, (Nat.pow_le_pow_right pb (by omega)).trans (big x hx).2⟩
    apply (card_le_card (split_largest pa)).trans
    apply le_trans (card_biUnion_le_card_mul _ _ ((k+1)*allowance k) ?_)
    · apply (Nat.mul_le_mul_right _ (sep.candidates_card pb pp big)).trans
      unfold allowance
      rw [pow_succ 8, Nat.factorial_succ]
      exact le_of_eq (by ring)
    · intro x _
      conv_rhs => rw [← card_range (k+1)]
      apply card_biUnion_le_card_mul
      intro i _
      exact card_image_le.trans (ih smaller (P/x))


/-- Equal products of two ordered lists. -/
def collisions (A : Finset ℕ) (k : ℕ) :=
  ((tuples A k) ×ˢ (tuples A k)).filter (fun p => p.1.prod = p.2.prod)

theorem Separated.moment {A : Finset ℕ} {B : ℕ} (sep : Separated B A)
    (pb : 0 < B) (k : ℕ) (big : ∀ x ∈ A, 1 < x ∧ B^(4*k) ≤ x) :
    (collisions A k).card ≤ allowance k * A.card^k := by
  have cover : collisions A k ⊆ (tuples A k).biUnion
      (fun l => (representations A k l.prod).image (fun r => (l,r))) := by
    rintro ⟨l, r⟩ h
    obtain ⟨h, eq⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨l, (mem_product.mp h).1, mem_image.mpr
      ⟨r, mem_filter.mpr ⟨(mem_product.mp h).2, eq.symm⟩, rfl⟩⟩
  rw [Nat.mul_comm, ← tuples_card]
  apply (card_le_card cover).trans
  apply card_biUnion_le_card_mul
  intro l _
  exact card_image_le.trans (sep.multiplicity pb k big _)

/-- Pointwise multiplicity, uniform in the product, starting value,
and division exponents. -/
theorem Sample.multiplicity {A : Finset ℕ} {n L : ℕ} (s : Sample n L A) (pos : 0 < n)
    (k : ℕ) (high : ∀ x ∈ A, 6^(L*(4*k)) < x) (P : ℕ) :
    (representations A k P).card ≤ 8^k * k.factorial^3 := by
  apply (s.separated pos).multiplicity (by positivity) k _ P
  intro x hx
  rw [← pow_mul]
  exact ⟨lt_of_le_of_lt (show 0 < 6^(L*(4*k)) by positivity) (high x hx), (high x hx).le⟩

theorem Sample.moment {A : Finset ℕ} {n L : ℕ} (s : Sample n L A) (pos : 0 < n)
    (k : ℕ) (high : ∀ x ∈ A, 6^(L*(4*k)) < x) :
    (collisions A k).card ≤ 8^k * k.factorial^3 * A.card^k := by
  apply (s.separated pos).moment (by positivity) k
  intro x hx
  rw [← pow_mul]
  exact ⟨lt_of_le_of_lt (show 0 < 6^(L*(4*k)) by positivity) (high x hx), (high x hx).le⟩

/-- The eighth moment requires no restriction on the total length of
the even runs, even for a sample chosen after observing the orbit. -/
theorem Sample.eighth {A : Finset ℕ} {n L : ℕ} (s : Sample n L A) (pos : 0 < n)
    (high : ∀ x ∈ A, 6^(16*L) < x) :
    (collisions A 4).card ≤ 56623104 * A.card^4 := by
  have h := s.moment pos 4 (by rw [Nat.mul_comm L]; exact high)
  exact h

end Products
end ConjectureLab.Collatz
