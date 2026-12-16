module

public import ConjectureLab.CollatzLocalDescent
public import ConjectureLab.CollatzBalancedExcursion
import Mathlib.Tactic.Linarith

/-!
# Record gaps, short strict descents and repeated exact cuts

A test at every position up to a strict terminal record is equivalent
to bounding all gaps between consecutive strict records. On a large
enough state the short descent test uses only the local odd counts.
An alternating odd-even run preserves the truth value of exactness.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced.RecordGaps

open Partners Sparse LocalDescent

variable {x y i j k t u s n H D J w : ℕ}

def Low (x i : ℕ) : Prop :=
  ∀ j < i, orbit shortcut i x < orbit shortcut j x

/-- The first smaller value after a strict record. -/
def Gap (x i j : ℕ) : Prop :=
  Low x i ∧ i < j ∧ orbit shortcut j x < orbit shortcut i x ∧
    ∀ k, i < k → k < j → orbit shortcut i x ≤ orbit shortcut k x

def Bounded (H x t : ℕ) : Prop :=
  ∀ i j, j ≤ t → Gap x i j → j ≤ i+H

theorem Gap.last (h : Gap x i j) : Low x j := by
  obtain ⟨r,_,l,q⟩ := h
  intro k a
  rcases lt_trichotomy k i with e|e|e
  · exact l.trans (r _ e)
  · exact e.symm ▸ l
  exact lt_of_lt_of_le l (q _ e a)

theorem Gap.none (h : Gap x i j) (l : i < k) (r : k < j) :
    ¬ Low x k :=
  fun p => (h.2.2.2 _ l r).not_gt (p i l)

theorem next (p : Low x i) (last : Low x t) (l : i < t) :
    ∃ j ≤ t, Gap x i j := by
  classical
  have ex : ∃ k, orbit shortcut k x < orbit shortcut i x := ⟨t,last _ l⟩
  have e := Nat.find_spec ex
  have a : i < Nat.find ex := by
    rcases lt_trichotomy i (Nat.find ex) with r|r|r
    · exact r
    · exact (e.ne (congrArg (fun j => orbit shortcut j x) r.symm)).elim
    exact (e.not_ge (p _ r).le).elim
  exact ⟨Nat.find ex,Nat.find_min' ex (last _ l),p,a,e,
    fun _ _ r => le_of_not_gt (Nat.find_min ex r)⟩

theorem gap_iff :
    Gap x i j ↔ Low x i ∧ i < j ∧ Low x j ∧
      ∀ k, i < k → k < j → ¬ Low x k := by
  refine ⟨fun g => ⟨g.1,g.2.1,g.last,fun _ => g.none⟩,?_⟩
  rintro ⟨p,l,r,b⟩
  obtain ⟨k,a,g⟩ := next p r l
  obtain rfl : k = j := a.eq_or_lt.resolve_right fun lt => b k g.2.1 lt g.last
  exact g

/-- The next record ends the wait for every interior position. -/
theorem Gap.interior (h : Gap x i j) (l : i ≤ k) (r : k < j) :
    Drops (j-k) (orbit shortcut k x) := by
  refine ⟨j-k,by omega,le_rfl,?_⟩
  rw [← shortcut_orbit_add,Nat.add_sub_of_le r.le]
  rcases l.eq_or_lt with e|e
  · exact e ▸ h.2.2.1
  exact lt_of_lt_of_le h.2.2.1 (h.2.2.2 _ e r)

theorem Gap.drop_iff (h : Gap x i j) :
    Drops H (orbit shortcut i x) ↔ j ≤ i+H := by
  constructor
  · rintro ⟨k,p,l,d⟩
    rw [← shortcut_orbit_add] at d
    by_contra! a
    exact d.not_ge (h.2.2.2 _ (by omega) (by omega))
  intro b
  obtain ⟨k,p,l,d⟩ := h.interior le_rfl h.2.1
  exact ⟨k,p,by omega,d⟩

/-- Bounding the waits at records controls the waits at all positions. -/
theorem all_iff (last : Low x t) :
    (∀ i < t, Drops H (orbit shortcut i x)) ↔ Bounded H x t := by
  constructor
  · intro h i j b g
    exact g.drop_iff.mp (h i (lt_of_lt_of_le g.2.1 b))
  intro h i l
  obtain ⟨s,u,y,p⟩ := exists_first H x
  by_cases r : i < s
  · exact p.2.1 i r
  have a : Low x s := by
    intro j b
    rw [p.1.1]
    exact p.above b
  obtain ⟨j,b,g⟩ := next a last (by omega)
  have e := g.drop_iff.mpr (h _ _ b g)
  rw [p.1.1] at e
  exact (p.2.2 e).elim

theorem first_iff : First H t u x y ↔
    Path t u x y ∧ Low x t ∧ Bounded H x t ∧ ¬ Drops H y := by
  constructor
  · intro p
    have a : Low x t := by
      intro j l
      rw [p.1.1]
      exact p.above l
    exact ⟨p.1,a,(all_iff a).mp p.2.1,p.2.2⟩
  rintro ⟨q,a,b,g⟩
  exact ⟨q,(all_iff a).mpr b,g⟩

theorem chain_iff_gaps (hd : 40 ≤ D) (hl : 4*D ≤ J) (reg : Control J w x t) :
    Chain D J H w x 0 0 x t u y ↔
    Path t u x y ∧ Low x t ∧ Bounded H x t ∧ ¬ Drops H y :=
  (chain_iff hd hl reg).trans first_iff

/-- At a sufficiently large input a strict drop is equivalent to
a comparison of two powers. The boundary x = 3^k is allowed. -/
theorem short_iff (big : 3^k ≤ x) :
    orbit shortcut k x < x ↔ 3^(oddSteps k x) < 2^k := by
  obtain ⟨lo,hi⟩ := shortcut_envelope k x
  constructor
  · intro l
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt lo
      (Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos k)))
  intro l
  have e : 2^k * (orbit shortcut k x + 1) ≤ 2^k*x := by
    calc
      _ ≤ 3^oddSteps k x * x + 3^k := hi
      _ ≤ 3^oddSteps k x * x + x := Nat.add_le_add_left big _
      _ = (3^oddSteps k x + 1)*x := by rw [Nat.add_mul,one_mul]
      _ ≤ 2^k*x := Nat.mul_le_mul_right x l
  exact Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos k)

theorem barrier_iff (big : 3^H ≤ x) :
    ¬ Drops H x ↔ ∀ k ≤ H, 2^k ≤ 3^(oddSteps k x) := by
  rw [no_drop_iff]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro b
  have l := short_iff (x := x) (k := k)
    ((Nat.pow_le_pow_right (by decide : 0 < 3) b).trans big)
  exact le_iff_le_iff_lt_iff_lt.mpr l

def Alternates (x i n : ℕ) : Prop :=
  ∀ j < n, orbit shortcut (2*(i+j)) x % 2 ≠ 0 ∧
    orbit shortcut (2*(i+j)+1) x % 2 = 0

theorem pair_iff (p : 0 < x) (a : orbit shortcut (2*i) x % 2 ≠ 0)
    (b : orbit shortcut (2*i+1) x % 2 = 0) :
    ExactCut x (i+1) ↔ ExactCut x i := by
  obtain ⟨c,h⟩ := next_odd a
  obtain ⟨d,g⟩ := next_even b
  rw [exactCut_iff p,exactCut_iff p,show 2*(i+1)=2*i+1+1 by omega,d,c]
  have e : off x (2*i+1+1) < 1 ↔ off x (2*i) < 1 := by
    constructor <;> intro q <;> linarith only [q,h,g]
  rw [e,Nat.add_right_cancel_iff]

theorem Alternates.exact_iff (h : Alternates x i n) (p : 0 < x) :
    ExactCut x (i+n) ↔ ExactCut x i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b⟩ := h n (by omega)
    rw [show i+n.succ=i+n+1 by omega,pair_iff p a b]
    exact ih fun j l => h _ (by omega)

end ConjectureLab.Collatz.Balanced.RecordGaps
