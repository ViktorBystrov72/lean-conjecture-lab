module

public import ConjectureLab.CollatzPrefixRuns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short odd tails and a rational interval for the prefix clocks

All inequalities are over natural numbers. In a band [R,H) with no
run start, the prefix ends at the first odd start below R, or at 1.
-/

@[expose] public section
namespace ConjectureLab.Collatz.PrefixRuns

open Delays

variable {x y z R H a b s t d u v w k j : ℕ} {xs : List ℕ}

/-- The rational 2^s y / 3^a lies between x and
(1+1/H)^k x. The inequalities are written with denominators cleared. -/
structure Near (x H k s a y : ℕ) : Prop where
  lower : 3^a*x ≤ 2^s*y
  upper : H^k * (2^s*y) ≤ (H+1)^k * (3^a*x)

theorem Near.start (x H k : ℕ) : Near x H k 0 0 x := by
  constructor
  · simp
  simpa using Nat.mul_le_mul_right x (Nat.pow_le_pow_left (Nat.le_succ H) k)

theorem Near.pad (p : Near x H k s a y) (u : ℕ) :
    Near (2^u*x) H k (u+s) a y := by
  constructor
  · rw [pow_add,mul_assoc,mul_left_comm]
    exact Nat.mul_le_mul_left _ p.lower
  calc
    _ = 2^u * (H^k * (2^s*y)) := by rw [pow_add]; ring
    _ ≤ 2^u * ((H+1)^k * (3^a*x)) := Nat.mul_le_mul_left _ p.upper
    _ = _ := by ring

theorem Block.high (e : Block x a b y) (h : H ≤ x) :
    H * (2^(a+b)*y) ≤ (H+1) * (3^a*x) := by
  apply (Nat.mul_le_mul_left H e.bracket.2).trans
  calc
    _ = 3^a * (H*x+H) := by ring
    _ ≤ 3^a * (H*x+x) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h _)
    _ = _ := by ring

theorem Near.prepend (p : Near y H k s j z) (e : Block x a b y) (h : H ≤ x) :
    Near x H (k+1) (a+b+s) (a+j) z := by
  constructor
  · calc
      _ = 3^j * (3^a*x) := by rw [pow_add]; ring
      _ ≤ 3^j * (2^(a+b)*y) := Nat.mul_le_mul_left _ e.bracket.1
      _ = 2^(a+b) * (3^j*y) := by ring
      _ ≤ 2^(a+b) * (2^s*z) := Nat.mul_le_mul_left _ p.lower
      _ = _ := by rw [pow_add]; ring
  calc
    _ = (H*2^(a+b)) * (H^k*(2^s*z)) := by rw [pow_succ,pow_add]; ring
    _ ≤ (H*2^(a+b)) * ((H+1)^k*(3^j*y)) := Nat.mul_le_mul_left _ p.upper
    _ = ((H+1)^k*3^j) * (H*(2^(a+b)*y)) := by ring
    _ ≤ ((H+1)^k*3^j) * ((H+1)*(3^a*x)) := Nat.mul_le_mul_left _ (e.high h)
    _ = _ := by rw [pow_succ,pow_add]; ring

/-- Small tails include the whole odd part when the prefix used only
halvings. After an odd step the endpoint must be a unit at three. -/
structure Tail (k R a y v w : ℕ) : Prop where
  small : y < R
  unit : 0 < a → ¬3 ∣ y
  source : ∃ zs, Chain y zs v w ∧ zs.length ≤ k ∧ (0 < a → zs.length < k)

theorem Tail.clock (h : Tail k R a y v w) : Clock y v w := by
  obtain ⟨_,p,_⟩ := h.source
  exact p.clock

theorem Tail.odd (h : Tail k R a y v w) : y%2=1 := by
  obtain ⟨_,p,_⟩ := h.source
  exact p.odd

theorem Tail.step (p : Tail k R j z v w) (e : Block x a b y)
    (eq : j=0 → z=y) : Tail (k+1) R (a+j) z v w := by
  obtain ⟨zs,f,r,_⟩ := p.source
  refine ⟨p.small,?_,zs,f,by omega,by omega⟩
  intro _
  by_cases hj : j=0
  · rw [eq hj]
    exact e.unit
  exact p.unit (by omega)

def Free (R H : ℕ) (xs : List ℕ) : Prop :=
  ∀ z ∈ xs, z < R ∨ H ≤ z

/-- No search over intermediate odd inputs is needed to describe the
test. Only the two prefix counts and the small suffix occur. -/
theorem Chain.cut (c : Chain x xs t d) (hk : xs.length ≤ k)
    (hR : 1 < R) (g : Free R H xs) :
    ∃ s a y v w, Near x H k s a y ∧ Tail k R a y v w ∧
      t=s+v ∧ d=a+w ∧ (a=0 → y=x) := by
  induction c generalizing k with
  | done => exact ⟨0,0,1,0,0,Near.start _ _ _,
      ⟨hR,by simp,[],.done,by simp,by simp⟩,rfl,rfl,fun _ => rfl⟩
  | @step x a b y t d xs e f ih =>
    rcases g x (by simp) with lo|hi
    · exact ⟨0,0,x,_,_,Near.start _ _ _,⟨lo,by simp,_,.step e f,hk,by simp⟩,
        by omega,by omega,fun _ => rfl⟩
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨s,j,z,v,w,h,p,ht,hd,l⟩ :=
        ih (k:=k) (by simpa using hk) (fun z hz => g z (List.mem_cons_of_mem _ hz))
      have := e.ones
      exact ⟨_,_,_,_,_,h.prepend e hi,p.step e l,by omega,by omega,by omega⟩

/-- A numerical window uses only the interval of possible starts, a
budget for odd inputs, and the two thresholds. -/
structure Match (L U B k R H s a y v w : ℕ) : Prop where
  bound : a ≤ B
  small : Tail k R a y v w
  lower : 3^a*L ≤ 2^s*y
  upper : H^k * (2^s*y) ≤ (H+1)^k * (3^a*U)

variable {L U B : ℕ}

def Vote (L U B k R H t d : ℕ) : Prop :=
  ∃ s a y v w, Match L U B k R H s a y v w ∧ t=s+v ∧ d=a+w

theorem Chain.vote (c : Chain x xs t d) (hk : xs.length ≤ k)
    (hR : 1 < R) (g : Free R H xs) (lo : L ≤ 2^u*x)
    (hi : 2^u*x ≤ U) (bd : d ≤ B) : Vote L U B k R H (u+t) d := by
  obtain ⟨s,a,y,v,w,p,z,h,l,_⟩ := c.cut hk hR g
  have f := p.pad u
  exact ⟨u+s,a,y,v,w,⟨by omega,z,(Nat.mul_le_mul_left _ lo).trans f.lower,
    f.upper.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi))⟩,by omega,l⟩

end ConjectureLab.Collatz.PrefixRuns
