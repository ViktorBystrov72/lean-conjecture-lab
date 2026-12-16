module

public import ConjectureLab.CollatzOffsetGraph
public import ConjectureLab.CollatzResidueCeiling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decoding an intermediate Collatz state from a high prefix

At a cut preceded by L even inputs, round the observed prefix on the
grid with denominator 3^M. A bound M on the number of odd inputs
makes both the integer at the cut and the exact count recoverable.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays

variable {x y z c r i j L M a b q W s u t d : ℕ}

/-- A rectangle of width one after rescaling the high prefix.
The unknown x is between 2^q W and 2^q (W+1), with the right
endpoint excluded. At time q+r the encoded integer is 3^(M-a)y. -/
structure Read (W r M a y : ℕ) : Prop where
  cap : a ≤ M
  unit : 0 < a → ¬ 3 ∣ y
  lo : 3^M*W ≤ 2^r*(3^(M-a)*y)
  hi : 2^r*(3^(M-a)*y) < 3^M*W + 2^r

private theorem exponent (p : Read W r M a y) (h : b ≤ M)
    (e : 3^(M-a)*y = 3^(M-b)*z) : a ≤ b := by
  by_contra! bad
  have := p.cap
  obtain ⟨k,f⟩ := Nat.exists_eq_add_of_le (show M-a+1 ≤ M-b by omega)
  rw [f,add_assoc,pow_add,mul_assoc] at e
  have g := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^(M-a)) e
  apply p.unit (by omega)
  rw [g,pow_add,pow_one,mul_assoc]
  exact dvd_mul_right _ _

theorem Read.unique (p : Read W r M a y) (h : Read W r M b z) : a=b ∧ y=z := by
  have f (c e : ℕ) (lo : 3^M*W ≤ 2^r*e)
      (hi : 2^r*c < 3^M*W+2^r) : c ≤ e := by
    by_contra! bad
    have g := Nat.mul_le_mul_left (2^r) (show e+1 ≤ c from bad)
    rw [Nat.mul_succ] at g
    omega
  have e := le_antisymm (f _ _ h.lo p.hi) (f _ _ p.lo h.hi)
  have eq := le_antisymm (exponent p h.cap e) (exponent h p.cap e.symm)
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (3:ℕ)^(M-a)) e⟩

private theorem offset (s x : ℕ) :
    3^oddSteps s x*x ≤ 2^s*orbit shortcut s x ∧
    2^s*orbit shortcut s x < 3^oddSteps s x*(x+2^s) := by
  obtain ⟨w,p,e⟩ := Positions.of_path
    (show Path s (oddSteps s x) x (orbit shortcut s x) from ⟨rfl,rfl⟩)
  have f : w+2^s ≤ 3^oddSteps s x*2^s :=
    (Nat.le_mul_of_pos_left (w+2^s) (Nat.two_pow_pos _)).trans (OffsetGraph.envelope p)
  have := Nat.two_pow_pos s
  rw [mul_add]
  omega

theorem only_halves (p : oddSteps (s+L) x = oddSteps s x) :
    orbit shortcut s x = 2^L * orbit shortcut (s+L) x := by
  rw [oddSteps_add] at p
  have f := Positions.of_path (show Path L 0 (orbit shortcut s x)
    (orbit shortcut L (orbit shortcut s x)) from ⟨rfl,by omega⟩)
  obtain ⟨w,h,e⟩ := f
  cases h
  rw [shortcut_orbit_add]
  simpa using e

/-- The same inequality admits a real gap threshold, expressed here
as the integer condition 2*3^M ≤ 2^L. -/
theorem read (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (large : 2*3^M ≤ 2^L)
    (cap : oddSteps (q+i+L) x ≤ M)
    (flat : oddSteps (q+i+L) x = oddSteps (q+i) x) :
    Read W (i+L) M (oddSteps (q+i+L) x) (orbit shortcut (q+i+L) x) := by
  let a := oddSteps (q+i) x
  let y := orbit shortcut (q+i+L) x
  have e : 3^(M-a)*3^a = 3^M := by
    rw [← pow_add,Nat.sub_add_cancel (show a ≤ M by unfold a; omega)]
  have t : 3^(M-a)*(2^(q+i)*orbit shortcut (q+i) x) =
      2^q * (2^(i+L)*(3^(M-a)*y)) := by
    rw [only_halves flat,pow_add,pow_add]
    unfold y
    ring
  have h := offset (q+i) x
  have p : 2^q*(3^M*W) ≤ 2^q * (2^(i+L)*(3^(M-a)*y)) := by
    calc
      _ = 3^M*(2^q*W) := by ring
      _ ≤ 3^M*x := Nat.mul_le_mul_left _ lo
      _ = 3^(M-a)*(3^a*x) := by rw [← mul_assoc,e]
      _ ≤ _ := (Nat.mul_le_mul_left _ h.1).trans_eq t
  have b : x+2^(q+i) ≤ 2^q*W + 2*2^(q+i) := by
    rw [Nat.mul_succ] at hi
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right q i)
    omega
  have g : 2^q * (2^(i+L)*(3^(M-a)*y)) < 2^q*(3^M*W+2^(i+L)) := by
    calc
      _ = 3^(M-a)*(2^(q+i)*orbit shortcut (q+i) x) := t.symm
      _ < 3^(M-a)*(3^a*(x+2^(q+i))) :=
        Nat.mul_lt_mul_of_pos_left h.2 (by positivity)
      _ = 3^M*(x+2^(q+i)) := by rw [← mul_assoc,e]
      _ ≤ 3^M*(2^q*W + 2*2^(q+i)) := Nat.mul_le_mul_left _ b
      _ = 2^q*(3^M*W)+(2*3^M)*2^(q+i) := by ring
      _ ≤ 2^q*(3^M*W)+2^L*2^(q+i) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ large) _
      _ = _ := by rw [pow_add,pow_add]; ring
  exact ⟨cap,fun pos => unit_target pos,
    by rw [flat]; exact Nat.le_of_mul_le_mul_left p (Nat.two_pow_pos _),
    by rw [flat]; exact Nat.lt_of_mul_lt_mul_left g⟩

end ConjectureLab.Collatz.OddBudget
