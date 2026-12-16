module

public import ConjectureLab.CollatzOddBudgetClock
public import ConjectureLab.CollatzCoalescenceImbalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One candidate per odd count

Try the ceiling of 3^a W / 8^a at time q+3a. The first row
where the actual count equals a is exact. Until that row the
error measured in state units is strictly less than 4^(count-a).
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays Coalescence

variable {x y z v r i j L M a b q W R s u t d k w : ℕ}

/-- A convenient bound independent of the exact locations of the odd inputs. -/
theorem quarter (p : Positions.Pattern s b w) :
    4*w+2^s ≤ 3^b*2^s := by
  induction p with
  | nil => simp
  | @snoc k s a w _ h ih =>
    have f : 2*2^k ≤ 2^s := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) h
    rw [pow_succ',mul_assoc]
    have c := Nat.mul_le_mul_left (3^a) f
    rw [mul_left_comm] at c
    have := Nat.le_mul_of_pos_left (2^s) (by positivity : 0 < (3:ℕ)^a)
    omega

theorem quarter_offset (p : Path s b x y) :
    3^b*x ≤ 2^s*y ∧ 4*(2^s*y)+2^s ≤ 4*(3^b*x)+3^b*2^s := by
  obtain ⟨w,h,e⟩ := Positions.of_path p
  have := quarter h
  omega

/-- At row a the true counter is b and the state is y. -/
structure Close (W a b y : ℕ) : Prop where
  cnt : a ≤ b
  lo : 3^b*W ≤ 2^(3*a)*y
  hi : 2^(3*a)*y < 3^b*W+2^(3*a)*4^(b-a)

theorem initial_close (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1)) :
    Close W 0 (oddSteps q x) (orbit shortcut q x) := by
  let b := oddSteps q x
  have e := quarter_offset (show Path q b x (orbit shortcut q x) from ⟨rfl,rfl⟩)
  have comp (n : ℕ) : 5*3^n ≤ 4*4^n+1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      have := Nat.one_le_pow n 4 (by decide)
      rw [pow_succ' 3,pow_succ' 4]
      omega
  have l : 2^q*(3^b*W) ≤ 2^q*orbit shortcut q x := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ lo).trans e.1
  have h := Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < (3:ℕ)^b)
  rw [Nat.mul_succ,mul_add,mul_left_comm] at h
  have p : 5*(3^b*2^q) ≤ 4*(2^q*4^b)+2^q := by
    simpa only [add_mul,one_mul,mul_assoc,mul_comm (4^b) (2^q)] using
      Nat.mul_le_mul_right (2^q) (comp b)
  have j : 2^q*orbit shortcut q x < 2^q*(3^b*W+4^b) := by
    rw [mul_add]
    omega
  constructor
  · exact Nat.zero_le _
  · simpa using Nat.le_of_mul_le_mul_left l (Nat.two_pow_pos q)
  · simpa using Nat.lt_of_mul_lt_mul_left j

theorem Close.next (p : Close W a b y) (h : a < b) (v : Path 3 k y z) :
    Close W (a+1) (b+k) z := by
  obtain ⟨w,m,e⟩ := Positions.of_path v
  have l : 3^k*4^(b-a)+w ≤ 2^3*4^(b+k-(a+1)) := by
    have e₁ := quarter m
    rw [show (2:ℕ)^3 = 8 by rfl] at e₁
    have e₂ : 4 ≤ 4^(b-a) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ b-a by omega)
    have e₃ := Nat.mul_le_mul_left (3^k) e₂
    have e₄ := Nat.mul_le_mul_right (4^(b-a)) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) k)
    have f : 4^k*4^(b-a) = 4*4^(b+k-(a+1)) := by
      rw [← pow_add,← pow_succ',show k+(b-a) = b+k-(a+1)+1 by omega]
    rw [f] at e₄
    rw [show (2:ℕ)^3 = 8 by rfl]
    omega
  have u : 2^(3*(a+1))*z = 3^k*(2^(3*a)*y)+2^(3*a)*w := by
    rw [Nat.mul_succ,pow_add,mul_assoc,← e,mul_add,mul_left_comm]
  constructor
  · omega
  · rw [u,add_comm b k,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ p.lo).trans (Nat.le_add_right _ _)
  · rw [u,pow_add 3 b k,Nat.mul_succ 3 a,pow_add]
    calc
      _ < 3^k*(3^b*W+2^(3*a)*4^(b-a))+2^(3*a)*w :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left p.hi (by positivity)) _
      _ = 3^b*3^k*W+2^(3*a)*(3^k*4^(b-a)+w) := by ring
      _ ≤ _ := by
        rw [mul_assoc (2^(3*a)) (2^3)]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _

def NearRow (x q W a : ℕ) : Prop :=
  Close W a (oddSteps (q+3*a) x) (orbit shortcut (q+3*a) x)

theorem near_row (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (prior : ∀ i < a, oddSteps (q+3*i) x ≠ i) : NearRow x q W a := by
  induction a with
  | zero => simpa [NearRow] using initial_close lo hi
  | succ a ih =>
    have p := ih (fun i g => prior i (by omega))
    have l := p.cnt.lt_of_ne (Ne.symm (prior a (by omega)))
    unfold NearRow
    rw [Nat.mul_succ,← Nat.add_assoc,oddSteps_add (q+3*a) 3,shortcut_orbit_add (q+3*a) 3]
    exact p.next l ⟨rfl,rfl⟩

theorem crossing (lo : 2^q*W ≤ x) (hi : x < 2^q*(W+1))
    (h : 3*M ≤ R) (cap : oddSteps (q+R) x ≤ M) :
    ∃ a ≤ M, oddSteps (q+3*a) x = a := by
  by_contra! bad
  have l := (near_row lo hi (a:=M) (fun i g => bad i g.le)).cnt
  have u := (oddSteps_mono (Nat.add_le_add_left h q) x).trans cap
  exact bad M le_rfl (le_antisymm u l)

end ConjectureLab.Collatz.OddBudget
