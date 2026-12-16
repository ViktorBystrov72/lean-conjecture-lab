module

public import ConjectureLab.CollatzOctaveLists
public import ConjectureLab.CollatzHeightDecode
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Simultaneous packing of terminal ranks and odd values

A single integer records the terminal rank and the quotient by twice
the relevant power of three. Once this integer is fixed the schedule
is fixed, so the binomial estimate applies separately to each fiber.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

def pitchSize (l : ℕ) := 2*3^l

def stamp (m l : ℕ) (Y T : ℕ → ℕ) :=
  rank m l Y T + (Y l-m + 2*l*rank m l Y T)/pitchSize l

def capacity (M l : ℕ) := l+1+(M+2*l*l)/pitchSize l

variable {m M i j l h : ℕ} {Y T Z U : ℕ → ℕ}

namespace Block

variable (a : Block m l Y T) (b : Block m l Z U)
include a

theorem stamp_lt (p : m ≤ M) : stamp m l Y T < capacity M l := by
  have f := rank_le m l Y T
  have g := a.last
  have z := Nat.div_le_div_right (c:=pitchSize l)
    (Nat.add_le_add (show Y l-m ≤ M by omega) (Nat.mul_le_mul_left (2*l) f))
  unfold stamp capacity
  omega

include b

theorem stamp_order (p : rank m l Y T < rank m l Z U) :
    stamp m l Y T < stamp m l Z U := by
  have s := a.ordered_terminal b p
  have f := b.above l
  have d := Nat.mul_le_mul_left (2*l)
    (show rank m l Y T + 1 ≤ rank m l Z U from p)
  rw [Nat.mul_add,mul_one] at d
  exact Nat.add_lt_add_of_lt_of_le p (Nat.div_le_div_right (by omega))

theorem stamp_rank (p : stamp m l Y T = stamp m l Z U) :
    rank m l Y T = rank m l Z U :=
  le_antisymm (le_of_not_gt (fun v => p.symm.not_lt (b.stamp_order a v)))
    (le_of_not_gt (fun v => p.not_lt (a.stamp_order b v)))

theorem apart (p : ∀ i ≤ l, T i = U i) (v : Y 0 < Z 0) :
    Y l + pitchSize l ≤ Z l := by
  obtain ⟨s,k,d⟩ := a.run.difference b.run p v l le_rfl
  have j : 2 ≤ k := by
    by_contra! e
    have y := a.run.odd l
    have z := b.run.odd l
    have t : 3^l % 2 = 1 := by rw [Nat.pow_mod]; simp
    rcases (show k = 0 ∨ k = 1 by omega) with g|g <;> rw [g] at d <;>
      simp only [mul_one,mul_zero] at d <;> omega
  have u := Nat.mul_le_mul_left (3^l) j
  rw [← d,mul_comm] at u
  unfold pitchSize
  omega

theorem decode (p : stamp m l Y T = stamp m l Z U)
    (q : interior m l Y = interior m l Z) : Y 0 = Z 0 := by
  have d := a.stamp_rank b p
  have t := a.same_times b d q
  have x := a.above l
  have z := b.above l
  have g : 0 < pitchSize l := by unfold pitchSize; positivity
  unfold stamp at p
  rw [d] at p
  rcases lt_trichotomy (Y 0) (Z 0) with s|s|s
  · have f := a.apart b t s
    have v := Nat.div_le_div_right (c:=pitchSize l)
      (show Y l-m+2*l*rank m l Z U+pitchSize l ≤ Z l-m+2*l*rank m l Z U by omega)
    rw [Nat.add_div_right _ g] at v
    omega
  · exact s
  have f := b.apart a (fun i u => (t i u).symm) s
  have v := Nat.div_le_div_right (c:=pitchSize l)
    (show Z l-m+2*l*rank m l Z U+pitchSize l ≤ Y l-m+2*l*rank m l Z U by omega)
  rw [Nat.add_div_right _ g] at v
  omega

end Block

/-- Packing for an arbitrary finite family of blocks with distinct initial values. -/
theorem packed {α : Type*} {A : Finset α} {y t : α → ℕ → ℕ}
    (p : m ≤ M) (v : Set.InjOn (fun i => y i 0) A)
    (r : ∀ i ∈ A, Block m l (y i) (t i))
    (q : ∀ i ∈ A, count m (y i) (l+1) ≤ h) :
    A.card ≤ capacity M l * (slots l + h).choose h := by
  let f := fun i => stamp m l (y i) (t i)
  have g : Set.MapsTo f A (range (capacity M l)) :=
    fun i hi => mem_range.mpr ((r i hi).stamp_lt p)
  rw [card_eq_sum_card_fiberwise g]
  have e (j : ℕ) :
      (A.filter fun i => f i = j).card ≤ (slots l+h).choose h := by
    by_cases z : (A.filter fun i => f i = j).Nonempty
    · obtain ⟨u,hu⟩ := z
      obtain ⟨l₀,l₁⟩ := mem_filter.mp hu
      apply le_trans _ (sparse_card_le 0 h (slots l) (schedule m l (y u) (t u))
        (by simpa only [zero_add] using (r u l₀).slot_bound))
      apply card_le_card_of_injOn (fun i => interior m l (y i))
      · intro i hi
        obtain ⟨a,b⟩ := mem_filter.mp hi
        have s := (r i a).same_permits (r u l₀) ((r i a).stamp_rank (r u l₀)
          (b.trans l₁.symm))
        rw [← s]
        exact (r i a).level_list (q i a)
      intro i hi k hk eq
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨c,d⟩ := mem_filter.mp hk
      exact v a c ((r i a).decode (r k c) (b.trans d.symm) eq)
    simp [not_nonempty_iff_eq_empty.mp z]
  have u := sum_le_sum (s:=range (capacity M l)) (fun j _ => e j)
  rwa [sum_const,card_range,smul_eq_mul] at u

end ConjectureLab.Collatz.Returns.Octave
