module

public import ConjectureLab.CollatzTritTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The initial trits survive arbitrary lower digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

theorem cut (h : x / 3^k = y) (p : 0 < y) : bit x = bit y := by
  have u : 0 < (3:ℕ)^k := by positivity
  obtain ⟨l,r⟩ := place_bounds p
  have d : Nat.log 3 x = Nat.log 3 y + k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add,← Nat.le_div_iff_mul_le u,h]
      exact l
    rw [pow_succ',pow_add,← mul_assoc,← Nat.div_lt_iff_lt_mul u,h]
    exact r
  have h' : 2*place x ≤ x ↔ 2*place y ≤ y := by
    rw [place,d,pow_add,← mul_assoc,← Nat.le_div_iff_mul_le u,h,place]
  simp only [bit,h']

theorem horizontal (h : 2^i ≤ x) :
    bit (orbit shortcut i x) = bit (x / 2^i) :=
  cut (shortcut_digit_split i x).2.2.symm (Nat.div_pos h (by positivity))

theorem cylinder (h : x / 3^k = y) (l : 2^i ≤ y) :
    bit (orbit shortcut i x) = bit (orbit shortcut i y) := by
  have a : y ≤ x := h ▸ Nat.div_le_self x (3^k)
  rw [horizontal (l.trans a),horizontal l]
  apply cut (k:=k) _ (Nat.div_pos l (by positivity))
  rw [Nat.div_div_eq_div_mul,mul_comm,← Nat.div_div_eq_div_mul,h]

/-- An arbitrarily long interval of starts with the same initial observations.
No start there reaches one by the prescribed shortcut time. -/
theorem plenty (l : 2^n ≤ y) (B : ℕ) :
    ∃ z > B, ∀ x ∈ Icc z (z+B),
      (∀ i ≤ n, bit (orbit shortcut i x) = bit (orbit shortcut i y)) ∧
      (∀ i ≤ B, 1 < orbit shortcut i x) := by
  let k := B+2
  have w : 2^(B+1) < (3:ℕ)^k :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold k; omega : B+1 < k)).trans_le
      (Nat.pow_le_pow_left (by decide) _)
  have v := Nat.lt_two_pow_self (n:=B+1)
  have p : 0 < y := lt_of_lt_of_le (by positivity) l
  let z := y*3^k
  have u : 3^k ≤ z := Nat.le_mul_of_pos_left _ p
  refine ⟨z,by omega,?_⟩
  intro x a
  obtain ⟨b,c⟩ := mem_Icc.mp a
  have q : x / 3^k = y := Nat.div_eq_of_lt_le b (by rw [add_mul,one_mul]; unfold z at *; omega)
  refine ⟨fun _ g => cylinder q ((Nat.pow_le_pow_right (by decide) g).trans l),?_⟩
  intro i g
  have t : 2 ≤ x/2^i := by
    rw [Nat.le_div_iff_mul_le (by positivity),← pow_succ']
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ g)).trans
      (w.le.trans (u.trans b))
  rw [(shortcut_digit_split i x).2.2] at t
  exact t.trans (Nat.div_le_self _ _)

end
end ConjectureLab.Collatz.LeadTrit
