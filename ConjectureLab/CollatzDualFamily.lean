module

public import ConjectureLab.CollatzDualSharp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary odd depth, arbitrary interval width and arbitrary delay
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

theorem family (d n m w : ℕ) :
    ∃ x t, w < t ∧ Seed x t d ∧ budget d n m < 2^t := by
  let a := w+Nat.log 2 (budget d n m)+1
  let b := (2*a+1)*3^d
  have q : 2*a+1 ≤ b := Nat.le_mul_of_pos_right _ (by positivity)
  have l : 2 ≤ b := by unfold a at q; omega
  have g : 3^d ∣ 2^b+1 :=
    (Nat.pow_dvd_pow 3 (Nat.le_succ d)).trans (exponent d a)
  obtain ⟨x,f⟩ := seed l g
  have v : Nat.log 2 (budget d n m) + 1 ≤ d+b := by unfold a at q; omega
  exact ⟨x,d+b,by unfold a at q; omega,f,
    (Nat.lt_pow_succ_log_self (by decide) _).trans_le (Nat.pow_le_pow_right (by decide) v)⟩

theorem sharp (d n m w : ℕ) :
    ∃ x t, w < t ∧ Clock x t d ∧ ∀ i, 0 < i → i ≤ m →
      Match x (x+i) t d ∧ orbit grow d (x+i) = 2^t + offset d i ∧
      ∀ s k, Clock (x+i) s k →
        d+n < k ∧ t+n < s ∧ 4*(t+d)+5*t < 4*(s+k)+5*(Nat.log 2 (offset d i)+1) := by
  obtain ⟨x,t,l,f,g⟩ := family d n m w
  refine ⟨x,t,l,f.clock,fun i a b =>
    ⟨f.matches a b g,(f.offset_eq a b g).1,fun s k c => ?_⟩⟩
  obtain ⟨u,v⟩ := f.delay a b g c
  exact ⟨u,v,(f.delay_bound a b g c).2⟩

theorem no_earlier_test (d : ℕ) (P : (ℕ → ℕ) → Prop)
    (locality : ∀ u v, (∀ j ≤ d+2, u j = v j) → (P u ↔ P v)) :
    ¬∀ x, 0 < x → (P (reading x) ↔ ∃ t, Clock x t d) := by
  obtain ⟨x,t,_,c,g⟩ := sharp d 0 1 0
  obtain ⟨f,_,_⟩ := g 1 (by decide) le_rfl
  intro e
  obtain ⟨s,b⟩ := (e _ f.positive).mp ((locality _ _ f.same).mpr ((e x c.pos).mpr ⟨t,c⟩))
  exact (lt_irrefl d) (f.lower b)

end
end ConjectureLab.Collatz.BinaryReadings
