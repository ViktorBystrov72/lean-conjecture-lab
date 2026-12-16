module

public import ConjectureLab.CollatzHistoryThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exceptional branches in the twenty-gap comparison

Alongside the two endpoint scales p,q and their difference D, keep the
affine formula p * target = M * current + E for the reference suffix.
Here M is three to the number of gaps already removed. The final test
leaves two possible affine constants for a strict improvement.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

variable {p q D M E k g e m : ℕ}

/-- The two possible suffixes at the last comparison, with one odd input left. -/
def exceptional (p q D E : ℕ) : Prop :=
  p = 4*q ∧ D = q ∧
    ((2^31 ∣ p ∧ E = 6558925639) ∨ (2^30 ∣ p ∧ E = 6014141255))

instance (p q D E : ℕ) : Decidable (exceptional p q D E) := by
  unfold exceptional
  infer_instance

/-- The previous short-gap theorem handles a common suffix with equal scales.
Otherwise use the gap cutoff until there is just one odd input left. -/
def scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | 1, p, q, D, _, E => decide (2*p ≤ 4*D+q ∨ exceptional p q D E)
  | k+2, p, q, D, M, E =>
    let branch := fun G =>
      gapsOK 64 (fun P Q R =>
        if P = Q ∧ R = 0 then true else scan (k+1) P Q R (3*M) (G*E+M))
        (k+1) (G*p) (2*q) (2*(G*D+q))
    branch 2 && branch 4

set_option maxHeartbeats 8000000 in
theorem scan_twenty : scan 20 1 1 0 1 0 = true := by decide +kernel

theorem scan_step (a : scan (k+2) p q D M E = true) (h : g = 1 ∨ g = 2)
    (l : 0 < e) (f : 2^e*(2^g*D+q) + 2*(2^g*p) = 3*m) :
    (2^g*p)*3^(k+1) ≤ 2^(k+1)*m ∨
    (2^g*p ≤ m ∧ ((2^g*p = 2^e*q ∧ m = 2^g*p) ∨
      scan (k+1) (2^g*p) (2^e*q) (m-2^g*p) (3*M) (2^g*E+M) = true)) := by
  let next := fun P Q R =>
    if P = Q ∧ R = 0 then true else scan (k+1) P Q R (3*M) (2^g*E+M)
  have a' : gapsOK 64 next (k+1) (2^g*p) (2*q) (2*(2^g*D+q)) = true := by
    rw [scan,Bool.and_eq_true] at a
    rcases h with rfl|rfl
    · exact a.1
    exact a.2
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have b := gaps_test a' j
  rw [← mul_assoc (2^j) 2,← mul_assoc (2^j) 2,← pow_succ,f] at b
  rcases b with b|b
  · left
    rw [pow_succ 3] at b
    linarith only [b]
  obtain ⟨r,s⟩ := b (by omega)
  rw [show 3*m/3=m by omega] at s
  refine Or.inr ⟨by omega,?_⟩
  unfold next at s
  split at s
  next u => exact Or.inl ⟨u.1,by omega⟩
  exact Or.inr s

end ConjectureLab.Collatz.Histories
