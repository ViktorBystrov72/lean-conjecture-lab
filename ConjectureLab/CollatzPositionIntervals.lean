module

public import ConjectureLab.CollatzFamilyWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Certifying the two-position clock on a circle of exponents

Fix a unit w. For a gap k between the positions, write 3+2^k as
2^i*w modulo 3^(a+2). The represented exponents relative to w
run from i through i+t-k-1 modulo the period. Check coverage by a
chain of intervals, or exclude w by bounding all the right ends.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {a i k t w v M P u : ℕ}

theorem two_iff : (∃ x, Pattern t 2 x ∧ x ≡ v [MOD M]) ↔
    ∃ k i, 0 < k ∧ i+k < t ∧ 2^i*(3+2^k) ≡ v [MOD M] := by
  constructor
  · rintro ⟨x,p,e⟩
    cases p with
    | @snoc j _ _ _ p l =>
      cases p with
      | @snoc i _ _ _ p lt =>
        cases p
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt.le
        exact ⟨_,_,by omega,l,by rw [pow_add 2] at e; convert e using 1; ring⟩
  · rintro ⟨k,i,p,l,e⟩
    exact ⟨_,Pattern.two (by omega : i < i+k) l,by rw [pow_add 2]; convert e using 1; ring⟩

/-- P is included in the interval to cover. Each pair records a
gap and the exponent at the left end of its interval. -/
def chain (M P w t : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | u, [] => decide (P < u)
  | u, (k,i)::xs => decide (0 < k ∧ i ≤ u ∧ (2^i*w)%M=(3+2^k)%M) &&
      chain M P w t (i+(t-k)) xs

theorem chain_spec {L : List (ℕ × ℕ)} (c : chain M P w t u L = true) :
    ∀ e, u ≤ e → e ≤ P → ∃ x, Pattern t 2 x ∧ x ≡ 2^e*w [MOD M] := by
  induction L generalizing u with
  | nil =>
    simp only [chain,decide_eq_true_eq] at c
    omega
  | cons s tail ih =>
    obtain ⟨k,i⟩ := s
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨⟨pk,l,q⟩,c⟩ := c
    intro e le high
    by_cases h : i+(t-k) ≤ e
    · exact ih c e h high
    refine two_iff.mpr ⟨k,e-i,pk,by omega,?_⟩
    rw [show 2^e=2^(e-i)*2^i by rw [← pow_add,Nat.sub_add_cancel (by omega)],mul_assoc]
    exact (show 2^i*w ≡ 3+2^k [MOD M] from q).symm.mul_left _

theorem chain_cover {L : List (ℕ × ℕ)} (unit : ¬3 ∣ w)
    (c : chain (3^(a+2)) (period (a+1)) w t 1 L = true) : Cover a 2 t := by
  intro v hv
  obtain ⟨i,l,e⟩ := visit (a+1) 1 unit hv
  obtain ⟨x,p,b⟩ := chain_spec c (1+i) (by omega) (by omega)
  exact ⟨x,p,b.trans e⟩

/-- A certificate that no interval from gaps k and higher wraps
around the full period to the exponent zero. -/
def away (M P w t : ℕ) : ℕ → List ℕ → Bool
  | k, [] => decide (t ≤ k)
  | k, i::xs => decide (0 < i ∧ i+t ≤ P+k ∧ (2^i*w)%M=(3+2^k)%M) &&
      away M P w t (k+1) xs

theorem away_spec {L : List ℕ} (c : away M P w t k L = true) :
    ∀ j, k ≤ j → j < t → ∃ i, 0 < i ∧ i+t ≤ P+j ∧ 2^i*w ≡ 3+2^j [MOD M] := by
  induction L generalizing k with
  | nil =>
    simp only [away,decide_eq_true_eq] at c
    omega
  | cons i tail ih =>
    simp only [away,Bool.and_eq_true,decide_eq_true_eq] at c
    intro j l h
    rcases eq_or_lt_of_le l with rfl | p
    · exact ⟨_,c.1⟩
    · exact ih c.2 _ p h

theorem away_miss {L : List ℕ} (unit : ¬3 ∣ w)
    (c : away (3^(a+2)) (period (a+1)) w t 1 L = true) :
    ¬∃ x, Pattern t 2 x ∧ x ≡ w [MOD 3^(a+2)] := by
  intro h
  obtain ⟨k,i,p,l,e⟩ := two_iff.mp h
  obtain ⟨j,q,b,s⟩ := away_spec c k p (by omega)
  have f : 2^(i+j)*w ≡ 1*w [MOD 3^(a+2)] := by
    rw [one_mul,pow_add 2,mul_assoc]
    exact (s.mul_left _).trans e
  have ret := Nat.ModEq.cancel_right_of_coprime
    ((Nat.prime_three.coprime_iff_not_dvd.mpr unit).pow_left (a+2)) f
  exact (show i+j < period (a+1) by omega).not_ge (period_min (by omega) ret)

end
end Positions
end ConjectureLab.Collatz
