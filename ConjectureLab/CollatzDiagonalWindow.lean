module

public import ConjectureLab.CollatzDelayExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# First visits from windows of powers multiplied by the input
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

open Partners Positions Delays

variable {P S x y z j h k n w a b : ℕ}

/-- Ceiling division for positive arguments. -/
def upper (P S x j : ℕ) := (P^j*x - 1) / S^j + 1

/-- Each window can be read independently of all earlier windows. -/
def window (P S x j : ℕ) := (P^j*x - 1) / S^j % S

theorem upper_zero (p : 0 < x) (P S : ℕ) : upper P S x 0 = x := by
  simp [upper]
  omega

theorem upper_bounds (p : 0 < P) (s : 0 < S) (q : 0 < x) (j : ℕ) :
    P^j*x ≤ S^j * upper P S x j ∧ S^j * upper P S x j < P^j*x + S^j := by
  have a : 0 < P^j*x := by positivity
  have b : 0 < S^j := by positivity
  have g := Nat.lt_div_mul_add (a:=P^j*x-1) b
  have f := Nat.div_mul_le_self (P^j*x-1) (S^j)
  rw [upper, Nat.mul_comm (S^j) (_+1), Nat.add_mul, one_mul]
  omega

theorem upper_iff (p : 0 < P) (s : 0 < S) (q : 0 < x) :
    upper P S x j = y ↔ P^j*x ≤ S^j*y ∧ S^j*y < P^j*x + S^j := by
  have e := upper_bounds p s q j
  constructor
  · rintro rfl
    exact e
  rintro ⟨a,b⟩
  have c : 0 < S^j := by positivity
  rcases lt_trichotomy (upper P S x j) y with h|h|h
  · have m := Nat.mul_le_mul_left (S^j) h
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at m
    omega
  · exact h
  have m := Nat.mul_le_mul_left (S^j) h
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at m
  omega

/-- The correction bound keeps the accumulated error strictly below one. -/
theorem upper_succ (p : 0 < P) (s : 0 < S) (q : 0 < x)
    (bound : P + w ≤ S) (lift : P * upper P S x j + w = S * y) :
    upper P S x (j+1) = y := by
  obtain ⟨a,b⟩ := upper_bounds p s q j
  apply (upper_iff p s q).mpr
  have d := Nat.mul_le_mul_left P a
  have f := Nat.mul_lt_mul_of_pos_left b p
  have g := Nat.mul_le_mul_left (S^j) bound
  have v := congrArg (fun z => S^j*z) lift
  rw [pow_succ, pow_succ]
  constructor
  · linarith only [d,v,Nat.zero_le (S^j*w)]
  · linarith only [f,g,v]

def admissible (b a y : ℕ) : Prop :=
  ∃ w, Pattern b a w ∧ 3^a + w ≤ 2^b ∧ 2^b ∣ 3^a*y + w

def block (b a x y : ℕ) : Prop :=
  ∃ w, Pattern b a w ∧ 3^a + w ≤ 2^b ∧ 3^a*x + w = 2^b*y

theorem block.path (p : block b a x y) : Path b a x y := by
  obtain ⟨w,f,_,e⟩ := p
  exact path_exact.mpr ⟨w,f,e⟩

theorem block.admissible (p : block b a x y) : admissible b a x := by
  obtain ⟨w,f,g,e⟩ := p
  exact ⟨w,f,g,y,e⟩

theorem block.unique (p : block b a x y) (v : block b a x z) : y = z :=
  p.path.1.symm.trans v.path.1

theorem window_iff (b a x j : ℕ) :
    admissible b a (window (3^a) (2^b) x j + 1) ↔
    admissible b a (upper (3^a) (2^b) x j) := by
  have m : window (3^a) (2^b) x j + 1 ≡ upper (3^a) (2^b) x j [MOD 2^b] :=
    Nat.ModEq.add_right 1 (by
      change (_ % (2^b)) % (2^b) = _
      exact Nat.mod_mod _ _)
  unfold admissible
  exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ =>
    ((m.mul_left (3^a)).add_right w).dvd_iff dvd_rfl

def test (b a x n : ℕ) : Prop :=
  ∀ j < n, admissible b a (window (3^a) (2^b) x j + 1)

def chain (b a x : ℕ) : ℕ → ℕ → Prop
  | 0, y => x = y
  | n+1, y => ∃ z, chain b a x n z ∧ block b a z y

theorem chain.path (c : chain b a x n y) : Path (b*n) (a*n) x y := by
  induction n generalizing y with
  | zero =>
    simp only [chain] at c
    subst y
    simp [Partners.Path,orbit,oddSteps]
  | succ n ih =>
    obtain ⟨z,r,v⟩ := c
    rw [Nat.mul_succ, Nat.mul_succ]
    exact (ih r).join v.path

theorem test_succ (b a x n : ℕ) :
    test b a x (n+1) ↔ test b a x n ∧ admissible b a (upper (3^a) (2^b) x n) := by
  rw [← window_iff]
  simp only [test,Nat.forall_lt_succ_right]

theorem recognize (p : 0 < x) :
    chain b a x n y ↔ test b a x n ∧ upper (3^a) (2^b) x n = y := by
  induction n generalizing y with
  | zero => simp [chain,test,upper_zero p]
  | succ n ih =>
    rw [chain,test_succ]
    constructor
    · rintro ⟨z,r,v⟩
      obtain ⟨t,rfl⟩ := (ih.mp r)
      refine ⟨⟨t,v.admissible⟩,?_⟩
      obtain ⟨w,_,g,d⟩ := v
      exact upper_succ (by positivity) (by positivity) p g d
    rintro ⟨⟨t,w,r,g,y',e⟩,f⟩
    have h := upper_succ (by positivity) (by positivity) p g e
    rw [f] at h
    subst y'
    exact ⟨_,ih.mpr ⟨t,rfl⟩,w,r,g,e⟩

def success (b a x n : ℕ) : Prop :=
  test b a x n ∧ 3 * (2^b)^n < (3^a)^n * x ∧ (3^a)^n * x ≤ 4 * (2^b)^n

theorem success_iff (p : 0 < x) :
    success b a x n ↔ chain b a x n 4 := by
  rw [success,recognize p,upper_iff (by positivity) (by positivity) p]
  apply and_congr_right
  intro _
  rw [Nat.mul_comm _ 4]
  omega

theorem success.clock (s : success b a x n) : Clock x (b*n+2) (a*n) := by
  have p : 0 < x := by
    by_contra! e
    have := s.2.1
    rw [Nat.eq_zero_of_le_zero e, mul_zero] at this
    omega
  exact from_four p ((success_iff p).mp s).path

theorem success.first (s : success b a x n) : Arrival x ((b+a)*n+2) := by
  rw [show (b+a)*n+2 = b*n+2+a*n by ring]
  exact s.clock.first.2

end ConjectureLab.Collatz.Diagonal
