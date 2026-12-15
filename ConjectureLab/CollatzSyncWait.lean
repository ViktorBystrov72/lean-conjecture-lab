module

public import ConjectureLab.CollatzSyncAgreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The expected loss of at least half a binary digit on a common-parity step
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (delay aligned break_match)

variable {P : Node}

theorem equal_tick (g : ¬P.mixed) (i : ℕ) (b : i ≤ 1) :
    tick (3^P.a*i+P.x) = tick (3^(P.a+P.gap)*i+P.y) := by
  have e : tick P.x=tick P.y := not_ne_iff.mp g
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · simpa only [tick_zero] using e
  have := tick_one P.x P.a
  have := tick_one P.y (P.a+P.gap)
  omega

theorem waiting (g : ¬P.mixed) (i : ℕ) (b : i ≤ 1) :
    (P.child i).gap = P.gap ∧ (P.child i).x = shortcut (3^P.a*i+P.x) ∧
      (P.child i).y = shortcut (3^(P.a+P.gap)*i+P.y) := by
  rw [child_eq,one_label,one_label,equal_tick g i b,sorted]
  simp only
  split
  · exact ⟨by simp only; omega,rfl,rfl⟩
  omega

theorem wait_match (g : ¬P.mixed) (i : ℕ) (b : i ≤ 1) :
    3^P.gap * shortcut (3^P.a*i+P.x) ≡ shortcut (3^(P.a+P.gap)*i+P.y)
      [MOD 2^credit (P.child i)] := by
  have c := credit_ok (P.child i)
  obtain ⟨l,e,f⟩ := waiting g i b
  rwa [matched,l,e,f] at c

theorem wait_le (g : ¬P.mixed) (p : 0 < P.gap) (i : ℕ) (b : i ≤ 1) :
    credit (P.child i) ≤ credit P ∧
    (credit (P.child i) = credit P → credit (P.child i) = delay P.gap) := by
  have l := credit_le (P.child i)
  rw [(waiting g i b).1] at l
  rcases l.eq_or_lt with e|h
  · have d := wait_match g i b
    have a := equal_tick g i b
    have f := d.mul_left' 2
    rw [mul_left_comm 2,double,double,a,mul_add,mul_left_comm (3^P.gap)
      (3^tick _)] at f
    have v := f.of_mul_left 2
    have u := (mod_delay p e.le).mul_right (tick (3^(P.a+P.gap)*i+P.y))
    rw [one_mul] at u
    have q := (Nat.ModEq.add_right_cancel u v).cancel_left_of_coprime (Routing.pow32 _ _).symm
    exact ⟨credit_ge e.le ((aligned _ _ _ _ _ _).mp q),fun _ => e⟩
  have c := match_back (equal_tick g i b) p h (wait_match g i b)
  have := credit_ge (P := P) h ((aligned _ _ _ _ _ _).mp c)
  omega

end
end ConjectureLab.Collatz.Synchronization
