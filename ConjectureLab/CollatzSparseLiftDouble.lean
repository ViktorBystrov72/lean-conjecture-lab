module

public import ConjectureLab.CollatzSparseLiftPeak
public import ConjectureLab.CollatzContactTransport
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A one-bit first-visit reduction

An odd start with at least two even steps after the first odd run
shares a suffix with its binary prefix. The first-visit times
differ by one ordinary step when the start exceeds five.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

theorem double_paths (word : Piece x a 1) (last : orbit shortcut (a+1) x = y)
    (odd : y%2=1) :
    Partners.Path (a+2) (a+1) x (shortcut y) ∧
      Partners.Path (a+3) (a+1) (2*x+1) (shortcut y) := by
  have p : Partners.Path 1 1 y (shortcut y) := by simp [Partners.Path,orbit,oddSteps,odd]
  have f := word.formula
  rw [last,pow_one] at f
  have g : 2*shortcut y=3*y+1 := by rw [shortcut,ite_eq_right (by omega)]; omega
  have form : 2^(a+1)*(2^2*shortcut y+1) = 3^(a+1)*(2*x+1+1) := by
    rw [pow_succ 2 a,pow_succ 3]
    have l := congrArg ((2^a : ℕ)*·) g
    linarith only [f,l]
  obtain ⟨b,t⟩ := Piece.of_formula form
  exact ⟨(show Partners.Path (a+1) a x y from ⟨last,word.odds⟩).join p,t,b.odds⟩

theorem double_clock (word : Piece x a 1) (last : orbit shortcut (a+1) x = y)
    (odd : y%2=1) (live : 1 < y) (D : ℕ) :
    Delays.Arrival (2*x+1) D ↔ ∃ d, Delays.Arrival x d ∧ D=d+1 := by
  obtain ⟨p,q⟩ := double_paths word last odd
  have hi : 2 < shortcut y := by rw [shortcut,ite_eq_right (by omega)]; omega
  rw [Contacts.transfer q p hi]
  exact ⟨fun ⟨d,g,e⟩ => ⟨d,g,by omega⟩,fun ⟨d,g,e⟩ => ⟨d,g,by omega⟩⟩

theorem double_digit (size : 5 < x) (first : x+1=2^(a+1)*u)
    (test : 3^(a+1)*u%4=1) (D : ℕ) :
    Delays.Arrival x D ↔ ∃ d, Delays.Arrival (x/2) d ∧ D=d+1 := by
  rw [pow_succ',mul_assoc] at first test
  have h : x/2+1=2^a*u := by omega
  let y := (3^a*u)/2
  have odd : y%2=1 := by unfold y; omega
  have eq : 2*y+1=3^a*u := by unfold y; omega
  have hi : 1 < y := by
    have v := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a)
    omega
  have f : 2^a*(2^1*y+1)=3^a*(x/2+1) := by rw [h,pow_one,eq,mul_left_comm]
  obtain ⟨word,last⟩ := Piece.of_formula f
  have q := double_clock word last odd hi D
  rwa [show 2*(x/2)+1=x by omega] at q

theorem drop_two (size : 5 < x) (odd : x%2=1) (gap : 2 ≤ (jump x).zeros) (D : ℕ) :
    Delays.Arrival x D ↔ ∃ d, Delays.Arrival (x/2) d ∧ D=d+1 := by
  obtain ⟨b,_⟩ := jump_spec odd (by omega)
  obtain ⟨u,h,r⟩ := b.share
  obtain ⟨a,e⟩ := Nat.exists_eq_succ_of_ne_zero b.ones.ne'
  rw [e] at h r
  apply double_digit size h _ D
  rw [← r]
  have q : 4 ∣ 2^(jump x).zeros*(jump x).next :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 gap) _
  omega

theorem pow_three_four (a : ℕ) : 3^a%4 = if a%2=0 then 1 else 3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    split_ifs <;> omega

/-- This test only uses binary digits of x and x+1. -/
def dropBit (x : ℕ) : Bool :=
  decide (x%2=0 ∨ (if trailing (x+1)%2=0 then 1 else 3)*oddPart (x+1)%4=1)

theorem low_clock (size : 5 < x) (pass : dropBit x = true) (D : ℕ) :
    Delays.Arrival x D ↔ ∃ d, Delays.Arrival (x/2) d ∧ D=d+1 := by
  by_cases even : x%2=0
  · have p : Partners.Path 1 0 x (x/2) := by simp [Partners.Path,orbit,oddSteps,shortcut,even]
    rw [Contacts.arrival_iff p (by omega)]
    exact ⟨fun ⟨d,e,g⟩ => ⟨d,g,by omega⟩,fun ⟨d,g,e⟩ => ⟨d,by omega,g⟩⟩
  rw [dropBit,decide_eq_true_eq] at pass
  have c := pass.resolve_left even
  obtain ⟨eq,odd⟩ := split_spec (Nat.succ_pos x)
  have pos : trailing (x+1) ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at eq
    omega
  obtain ⟨a,e⟩ := Nat.exists_eq_succ_of_ne_zero pos
  rw [e] at eq c
  apply double_digit size eq _ D
  rwa [← pow_three_four,Nat.mod_mul_mod] at c

theorem drop_iff (size : 5 < x) (odd : x%2=1) :
    dropBit x = true ↔ 2 ≤ (jump x).zeros := by
  obtain ⟨b,v⟩ := jump_spec odd (by omega)
  obtain ⟨u,h,r⟩ := b.share
  have ou : u%2=1 := by
    by_contra! bad
    have z : 2 ∣ 3^(jump x).ones*u := dvd_mul_of_dvd_right (by omega : 2 ∣ u) _
    have t : 2 ∣ 2^(jump x).zeros*(jump x).next :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 b.zeros.ne') _
    omega
  obtain ⟨e,f⟩ := split_eq h ou
  rw [dropBit,decide_eq_true_eq,or_iff_right (by omega : ¬ x%2=0),e,f,← pow_three_four,
    Nat.mod_mul_mod,← r]
  constructor
  · intro high
    by_contra! bad
    have p := b.zeros
    rw [show (jump x).zeros=1 by omega,pow_one] at high
    omega
  intro gap
  have q : 4 ∣ 2^(jump x).zeros*(jump x).next :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 gap) _
  omega

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
