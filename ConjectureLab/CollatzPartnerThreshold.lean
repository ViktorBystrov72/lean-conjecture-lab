module

public import ConjectureLab.CollatzDiagonal
import Mathlib.Tactic.Linarith

/-!
# Crossing a fixed growth threshold

A single crossing at any binary scale suffices for a positive start
to reach one. In the converse direction a hit yields crossings on
the diagonal k = 4s for all sufficiently large s, with explicit multiplicity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

open Cover

variable {s k n b a i y : ℕ}

def Cross (s k n y : ℕ) : Prop :=
  orbit grow (4*s) (2^k*n) = orbit grow (4*s) y ∧ 2^(k+s)*n ≤ y

theorem Cross.reaches (h : Cross s k n y) (pos : 0 < n) (hs : 0 < s) :
    ReachesOne step n := by
  apply (reaches_iff_growth pos).mpr
  refine ⟨s,hs,?_⟩
  have low := h.2
  rw [pow_add,mul_assoc,mul_comm] at low
  have le := ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr low).trans (grow_upper h.1)
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm _ (3^_),
    pow_mul,← mul_assoc,← mul_pow] at le
  exact le

private theorem margin (hs : 5 ≤ s) : 2*162^s ≤ 192^s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

/-- Given a power of two at odd time a, prescribe the number b of
binary choices and any dilation k covering the indicated cost. -/
theorem many_cross (pos : 0 < n) (hit : orbit grow a n = 2^i) (ha : a ≤ s)
    (hs : 5 ≤ s) (count : b ≤ 4*s) (budget : 2*s+6*b+2*a+5 ≤ k+i) (bits : 6*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S, Cross s k n y := by
  obtain ⟨S,card,h⟩ := spread_error pos count bits
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨eq,le⟩ := h y hy
  have high : orbit grow (4*s) n = 2^(i+2*(4*s-a)) := by
    rw [show 4*s = a+(4*s-a) by omega,grow_add,hit,grow_powers]
    congr 2
    omega
  have low : 2*(2*2^(clock (4*s)+6*b)) ≤ 2^k*orbit grow (4*s) n := by
    rw [high,← pow_add,← pow_succ',← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold clock; omega)
  have big := (Nat.mul_le_mul_right n (margin hs)).trans (fast hit ha)
  have need : 2*(3^(4*s)*(2^(k+s)*n)) ≤ 2^k*orbit grow (4*s) n := by
    rw [pow_add,pow_mul]
    rw [show 162 = (3:ℕ)^4 * 2 by decide,mul_pow] at big
    linarith only [Nat.mul_le_mul_left (2^k) big]
  refine ⟨eq,Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 3) : 0 < 3^(4*s))⟩
  omega


/-- With one doubling per odd input the exponential multiplicity
only loses a fixed shift depending on when the start reaches one. -/
theorem diagonal_crossings (pos : 0 < n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ s ≥ A, ∃ S : Finset ℕ, S.card = 2^((s-A)/3) ∧
      ∀ y ∈ S, Cross s (4*s) n y := by
  obtain ⟨a,i,h⟩ := (reaches_iff_grow pos).mp reach
  refine ⟨a+5,fun s hs => ?_⟩
  exact many_cross pos h (by omega) (by omega) (by omega) (by omega) (by omega)

theorem reaches_iff_cross (pos : 0 < n) :
    ReachesOne step n ↔ ∃ s y, 0 < s ∧ Cross s (4*s) n y := by
  constructor
  · intro reach
    obtain ⟨A,h⟩ := diagonal_crossings pos reach
    obtain ⟨S,card,p⟩ := h (A+1) (by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (card.symm ▸ Nat.two_pow_pos _)
    exact ⟨A+1,y,by omega,p y hy⟩
  · rintro ⟨s,y,hs,h⟩
    exact h.reaches pos hs

theorem collatz_iff_cross :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ s y, 0 < s ∧ Cross s (4*s) n y := by
  exact forall_congr' fun _ => forall_congr' fun pos => reaches_iff_cross pos

end Partners
end ConjectureLab.Collatz
