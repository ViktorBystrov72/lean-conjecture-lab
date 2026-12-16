module

public import ConjectureLab.CollatzOddBudgetClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carry summaries of compressed binary blocks

Use the shifted nonnegative carry r. During a block of halvings the
update is (r + c*w + (2^s-1)*L) / 2^s, with exact divisibility.
For a long block there is at most one input-output pair.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Compressed

variable {c L s t w v r u z i j : ℕ}

/-- A block of s low digits, value w, passes the even-input test. -/
structure Link (c L s w r u : ℕ) : Prop where
  start : r < 3*L
  stop : u < 3*L
  eq : r + c*w + (2^s-1)*L = 2^s*u

theorem Link.output (a : Link c L s w r u) (b : Link c L s w r z) : u=z :=
  Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (a.eq.symm.trans b.eq)

theorem Link.input (a : Link c L s w r u) (b : Link c L s w z u) : r=z := by
  have := a.eq.trans b.eq.symm
  omega

theorem Link.unique (h : 3*L ≤ 2^s) (a : Link c L s w r u) (b : Link c L s w i j) :
    r=i ∧ u=j := by
  have order {x y p q : ℕ} (l : Link c L s w x p) (f : Link c L s w y q) : p ≤ q := by
    by_contra! e
    have g := Nat.mul_le_mul_left (2^s) (show q+1 ≤ p from e)
    rw [Nat.mul_succ,← l.eq,← f.eq] at g
    have := l.start
    omega
  have e := Nat.le_antisymm (order a b) (order b a)
  subst j
  exact ⟨a.input b,rfl⟩

theorem link_of_eq (cap : c ≤ L) (digit : w < 2^s) (low : r < 3*L)
    (e : r+c*w+(2^s-1)*L=2^s*u) : Link c L s w r u := by
  refine ⟨low,?_,e⟩
  have h := Nat.mul_le_mul_right w cap
  have k := Nat.mul_le_mul_right L (show w+1 ≤ 2^s from digit)
  have v : (2^s-1)*L+L=2^s*L := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.two_pow_pos s)]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
  rw [← e]
  nlinarith only [h,k,v,low,Nat.zero_le ((2^s-1)*L)]

private theorem parts (c L s t w v r : ℕ) :
    r+c*(w+2^s*v)+(2^(s+t)-1)*L =
      r+c*w+(2^s-1)*L + 2^s*(c*v+(2^t-1)*L) := by
  have l : 2^(s+t)-1 = (2^s-1)+2^s*(2^t-1) := by
    have h := Nat.two_pow_pos s
    have k := Nat.two_pow_pos t
    rw [pow_add,Nat.mul_sub,Nat.mul_one]
    have := Nat.le_mul_of_pos_right (2^s) k
    omega
  rw [l]
  ring

theorem Link.join (a : Link c L s w r u) (b : Link c L t v u z) :
    Link c L (s+t) (w+2^s*v) r z := by
  refine ⟨a.start,b.stop,?_⟩
  rw [parts,a.eq,← Nat.mul_add,← Nat.add_assoc,b.eq,pow_add,mul_assoc]

theorem link_iff (cap : c ≤ L) (digit : w < 2^s) :
    Link c L (s+t) (w+2^s*v) r z ↔
      ∃ u, Link c L s w r u ∧ Link c L t v u z := by
  refine ⟨fun h => ?_,fun ⟨_,a,b⟩ => a.join b⟩
  have p := h.eq
  rw [parts,pow_add,mul_assoc] at p
  have d : 2^s ∣ r+c*w+(2^s-1)*L :=
    (Nat.dvd_add_iff_left (dvd_mul_right (2^s) (c*v+(2^t-1)*L))).mpr
      ⟨_,p⟩
  obtain ⟨u,e⟩ := d
  have l := link_of_eq cap digit h.start e
  refine ⟨u,l,l.stop,h.stop,?_⟩
  rw [e,← Nat.mul_add,← Nat.add_assoc] at p
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) p

end ConjectureLab.Collatz.Compressed
