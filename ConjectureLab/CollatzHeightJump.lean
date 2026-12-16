module

public import ConjectureLab.CollatzReturnCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A certificate for early odd excursions

A node represents all starts n+b*j with current value y+a*j.
Read one bit of j, then take one shortcut. Tests on affine inequalities
can discard an entire progression. The clock counts ordinary steps.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Jump

variable {p q x n b y a t k j : ℕ}

/-- If the left slope is larger, test at a lower bound on the parameter. -/
def possible (n b y a L : ℕ) : Bool := decide (b ≤ a ∨ n+b*L ≤ y+a*L)

private theorem necessary {L : ℕ} (l : L ≤ j) (h : n+b*j ≤ y+a*j) :
    possible n b y a L = true := by
  simp only [possible,decide_eq_true_eq]
  rcases le_total b a with h'|h'
  · exact Or.inl h'
  right
  have f := Nat.mul_le_mul_right (j-L) h'
  rw [Nat.mul_sub,Nat.mul_sub] at f
  have := Nat.mul_le_mul_left a l
  have := Nat.mul_le_mul_left b l
  omega

/-- A positive certificate at the leaf witnesses an actual descent. -/
def drop : ℕ → ℕ → ℕ → Bool
  | 0, n, y => decide (y < n)
  | k+1, n, y => if y < n then true else drop k n (shortcut y)

def tick (y : ℕ) : ℕ := if y%2=0 then 1 else 2

theorem advance (y : ℕ) : orbit step (tick y) y = shortcut y := by
  by_cases e : y%2=0
  · simp [tick,shortcut,orbit,step,e]
  simp [tick,shortcut,orbit,step,e,show (3*y+1)%2=0 by omega]

private theorem no_drop (h : ∀ i, n ≤ orbit step i y) (k : ℕ) :
    drop k n y = false := by
  have a : n ≤ y := h 0
  induction k generalizing y with
  | zero => simp [drop,a.not_gt]
  | succ k ih =>
    rw [drop,ite_eq_right a.not_gt]
    have e (i : ℕ) : n ≤ orbit step i (shortcut y) := by
      rw [← advance,← travel]
      exact h _
    exact ih e (e 0)

def Flat (p q n y t : ℕ) : Prop :=
  (∀ i, n ≤ orbit step i y) ∧
  ∀ i, t+i ≤ 121 → orbit step i y % 2 = 1 → q*orbit step i y ≤ p*n

private theorem Flat.tail (h : Flat p q n y t) :
    Flat p q n (shortcut y) (t+tick y) := by
  constructor
  · intro i
    rw [← advance,← travel]
    exact h.1 _
  intro i l
  rw [← advance,← travel]
  exact h.2 _ (by omega)

/-- The start and current strides have already been doubled by the
choice of the next bit. The odd case also checks the height ceiling. -/
def branch (p q : ℕ) (next : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n b y a t : ℕ) : Bool :=
  let L := (2^71-n)/(2*b)
  if possible n (2*b) y (2*a) L &&
    (decide (121 < t ∨ y%2=0) || possible (q*y) (q*(2*a)) (p*n) (p*(2*b)) L) then
      next n (2*b) (shortcut y) (if y%2=0 then a else 3*a) (t+tick y)
  else true

def scan (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, b, y, _, _ => decide (2^75 ≤ b) && (decide (n < 2^71) || drop 256 n y)
  | k+1, n, b, y, a, t =>
    branch p q (scan p q k) n b y a t &&
    branch p q (scan p q k) (n+b) b (y+a) a t

private theorem choose_bit (u : 0 < b) (h : 2^71 ≤ n+2*b*j)
    (v : Flat p q (n+2*b*j) (y+2*a*j) t)
    (f : branch p q (scan p q k) n b y a t = true) :
    let A := if y%2=0 then a else 3*a
    scan p q k n (2*b) (shortcut y) A (t+tick y) = true ∧
      Flat p q (n+2*b*j) (shortcut y+A*j) (t+tick y) := by
  let L := (2^71-n)/(2*b)
  have l : L ≤ j := by
    apply (Nat.div_le_div_right (c:=2*b) (show 2^71-n ≤ 2*b*j by omega)).trans
    rw [Nat.mul_div_cancel_left j (by omega)]
  have e : (y+2*a*j)%2=y%2 := by rw [Nat.mul_assoc]; omega
  have a₁ := necessary l (show n+2*b*j ≤ y+2*a*j from v.1 0)
  have a₂ : (decide (121 < t ∨ y%2=0) ||
      possible (q*y) (q*(2*a)) (p*n) (p*(2*b)) L) = true := by
    rw [Bool.or_eq_true,decide_eq_true_eq]
    by_cases g : 121 < t ∨ y%2=0
    · exact Or.inl g
    right
    have f := v.2 0 (by omega) (by change (y+2*a*j)%2=1; omega)
    apply necessary l
    simpa only [orbit,mul_add,← mul_assoc] using f
  unfold branch at f
  dsimp only
  have w := v.tail
  have z : shortcut (y+2*a*j) = shortcut y + (if y%2=0 then a else 3*a)*j := by
    rw [shortcut,shortcut,e]
    split
    · rw [Nat.mul_assoc]; omega
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  rw [z,show tick (y+2*a*j)=tick y by simp only [tick,e]] at w
  unfold L at a₁ a₂
  exact ⟨by simpa only [a₁,a₂,Bool.true_and,ite_true] using f,w⟩

theorem sound (f : scan p q k n b y a t = true) (u : 0 < b)
    (h : 2^71 ≤ n+b*j) (w : n+b*j < 2^75) (v : Flat p q (n+b*j) (y+a*j) t) : False := by
  induction k generalizing n b y a t j with
  | zero =>
    simp only [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
    have e : j = 0 := by
      by_contra! r
      have := Nat.mul_le_mul_left b (show 1 ≤ j by omega)
      omega
    subst j
    simp only [mul_zero,add_zero] at h v
    exact Bool.false_ne_true ((no_drop v.1 256).symm.trans (f.2.resolve_left h.not_gt))
  | succ k ih =>
    have next : ∀ n y j, branch p q (scan p q k) n b y a t = true →
        2^71 ≤ n+2*b*j → n+2*b*j < 2^75 → Flat p q (n+2*b*j) (y+2*a*j) t → False := by
      intro x z i b₁ b₂ b₃ b₄
      obtain ⟨l,r⟩ := choose_bit u b₂ b₄ b₁
      exact ih l (by omega) b₂ b₃ r
    simp only [scan,Bool.and_eq_true] at f
    rcases Nat.even_or_odd j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show b*(j+j) = 2*b*j by ring] at h w v
      rw [show a*(j+j) = 2*a*j by ring] at v
      exact next _ _ _ f.1 h w v
    rw [show n+b*(2*j+1) = n+b+2*b*j by ring] at h w v
    rw [show y+a*(2*j+1) = y+a+2*a*j by ring] at v
    exact next _ _ _ f.2 h w v

theorem rise (f : scan p q 75 0 1 0 1 0 = true) (h : 2^71 ≤ x) (w : x < 2^75)
    (v : ∀ i, x ≤ orbit step i x) :
    ∃ i ≤ 121, orbit step i x % 2 = 1 ∧ p*x < q*orbit step i x := by
  by_contra! e
  apply sound (j:=x) f (by decide) (by simpa) (by simpa)
  simpa only [zero_add,one_mul] using (show Flat p q x x 0 from ⟨v,by simpa⟩)

end ConjectureLab.Collatz.Returns.Jump
