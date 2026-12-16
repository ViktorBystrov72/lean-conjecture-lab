module

public import ConjectureLab.CollatzSparseCrossing
import Mathlib.Tactic.Ring

/-!
# The first failure of a bounded local descent test

A point with no smaller value in the next H shortcuts always exists.
Its first occurrence is a strict record even if the full orbit later
goes lower. A sparse chain can test this finite condition at an
arbitrary supplied horizon and endpoint.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced.LocalDescent

open Partners Sparse

variable {x y z i s a t u k r H D J w : ℕ}

/-- A smaller value within the next H shortcuts. -/
def Drops (H x : ℕ) : Prop :=
  ∃ k, 0 < k ∧ k ≤ H ∧ orbit shortcut k x < x

/-- The first failure occurs at time t and odd count u, with value y. -/
def First (H t u x y : ℕ) : Prop :=
  Path t u x y ∧ (∀ i < t, Drops H (orbit shortcut i x)) ∧ ¬ Drops H y

theorem no_drop_iff : ¬ Drops H x ↔ ∀ k ≤ H, x ≤ orbit shortcut k x := by
  constructor
  · intro h k l
    by_cases e : k = 0
    · simp [e,orbit]
    exact le_of_not_gt fun r => h ⟨k,by omega,l,r⟩
  · rintro h ⟨k,_,l,r⟩
    exact (h k l).not_gt r

theorem exists_first (H x : ℕ) : ∃ t u y, First H t u x y := by
  classical
  have ex : ∃ y, ∃ t, orbit shortcut t x = y := ⟨x,0,rfl⟩
  obtain ⟨t,e⟩ := Nat.find_spec ex
  have stop : ∃ i, ¬ Drops H (orbit shortcut i x) := by
    refine ⟨t,no_drop_iff.mpr ?_⟩
    intro k _
    rw [← shortcut_orbit_add,e]
    exact Nat.find_min' ex ⟨t+k,rfl⟩
  refine ⟨Nat.find stop,_,_,⟨rfl,rfl⟩,?_,Nat.find_spec stop⟩
  intro i h
  exact not_not.mp (Nat.find_min stop h)

theorem First.unique {t' u' y' : ℕ}
    (l : First H t u x y) (h : First H t' u' x y') :
    t = t' ∧ u = u' ∧ y = y' := by
  rcases lt_trichotomy t t' with r|r|r
  · exact (l.2.2 (l.1.1 ▸ h.2.1 t r)).elim
  · subst t'
    exact ⟨rfl,l.1.2.symm.trans h.1.2,l.1.1.symm.trans h.1.1⟩
  exact (h.2.2 (h.1.1 ▸ l.2.1 t' r)).elim

/-- The suffix is independent of the path before its initial value. -/
theorem First.suffix (h : First H (s+t) (a+u) x z) (e : Path s a x y) :
    First H t u y z := by
  obtain ⟨⟨q,b⟩,p,r⟩ := h
  rw [shortcut_orbit_add,e.1] at q
  rw [oddSteps_add,e.1,e.2] at b
  refine ⟨⟨q,Nat.add_left_cancel b⟩,?_,r⟩
  intro i l
  have v := p (s+i) (by omega)
  rwa [shortcut_orbit_add,e.1] at v

private theorem strict_aux (h : First H t u x y) (l : i < t)
    (n : ℕ) (room : t ≤ i+n) : y < orbit shortcut i x := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    obtain ⟨k,p,b,e⟩ := h.2.1 i l
    rw [← shortcut_orbit_add] at e
    rcases lt_or_ge (i+k) t with r|r
    · exact lt_trans (ih (t-(i+k)) (by omega) r (by omega)) e
    obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le r
    rw [g,shortcut_orbit_add,h.1.1] at e
    exact lt_of_le_of_lt (no_drop_iff.mp h.2.2 j (by omega)) e

theorem First.above (h : First H t u x y) (l : i < t) :
    y < orbit shortcut i x :=
  strict_aux h l t (by omega)

/-- This gives strict first arrival from above in both maps. -/
theorem First.arrival (h : First H t u x y) : Fusion.First t u x y := by
  refine ⟨h.1,?_,?_⟩
  · rw [← h.1.2,Periods.expand,h.1.1]
  rw [← h.1.2]
  exact Fusion.expand_above (fun _ e => h.above e)

/-- Each odd input at least three increases the true value by at most 5/3. -/
theorem true_bound (h : ∀ i < t, 1 < orbit shortcut i x) :
    2^t * 3^(oddSteps t x) * orbit shortcut t x ≤ 10^(oddSteps t x) * x := by
  induction t generalizing x with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    have p : 1 < x := h 0 (by omega)
    have a := ih (x := shortcut x) fun i l => h (i+1) (by omega)
    by_cases e : x%2=0
    · have b : 2 * shortcut x = x := by simp [shortcut,e]; omega
      simp only [oddSteps,e,↓reduceIte,Nat.add_zero,orbit]
      calc
        _ = 2 * (2^t * 3^(oddSteps t (shortcut x)) * orbit shortcut t (shortcut x)) := by ring
        _ ≤ 2 * (10^(oddSteps t (shortcut x)) * shortcut x) := Nat.mul_le_mul_left _ a
        _ = _ := by rw [mul_left_comm,b]
    · have b : 6 * shortcut x ≤ 10*x := by simp [shortcut,e]; omega
      simp only [oddSteps,e,↓reduceIte,orbit]
      calc
        _ = 6 * (2^t * 3^(oddSteps t (shortcut x)) * orbit shortcut t (shortcut x)) := by ring
        _ ≤ 6 * (10^(oddSteps t (shortcut x)) * shortcut x) := Nat.mul_le_mul_left _ a
        _ = 10^(oddSteps t (shortcut x)) * (6 * shortcut x) := by ring
        _ ≤ 10^(oddSteps t (shortcut x)) * (10*x) := Nat.mul_le_mul_left _ b
        _ = _ := by ring

private theorem slope_lt (p : 0 < J) (h : 24*u ≤ 13*J) :
    10^u < 2^J * 3^u := by
  have hu : 7*u+1 ≤ 4*J := by omega
  have lt : 2^(7*u) < 2^(4*J) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [pow_succ]
    have := Nat.two_pow_pos (7*u)
    omega
  have l : (10^u)^4 < (2^J * 3^u)^4 := by
    calc
      _ = (10^4)^u := by rw [← pow_mul,← pow_mul,Nat.mul_comm u]
      _ ≤ (2^7 * 3^4)^u := Nat.pow_le_pow_left (by decide) u
      _ = 2^(7*u) * 3^(4*u) := by rw [mul_pow,← pow_mul,← pow_mul]
      _ < 2^(4*J) * 3^(4*u) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm J,Nat.mul_comm u]
  exact lt_of_not_ge fun e => l.not_ge (Nat.pow_le_pow_left e 4)

theorem true_drop (p : 0 < J) (q : 24 * oddSteps J x ≤ 13 * J)
    (h : ∀ i < J, 1 < orbit shortcut i x) : orbit shortcut J x < x := by
  have z : 1 < x := h 0 p
  apply Nat.lt_of_mul_lt_mul_left (a := 2^J * 3^(oddSteps J x))
  exact lt_of_le_of_lt (true_bound h)
    (Nat.mul_lt_mul_of_pos_right (slope_lt p q) (by omega))

/-- A certified descent at every full window and a strict terminal record
suffice for all the previous positions to pass the local test. -/
theorem of_record (p : 0 < J) (q : J ≤ H) (hy : 0 < y)
    (reg : Control J w x t) (path : Path t u x y)
    (above : ∀ i < t, y < orbit shortcut i x) (stop : ¬ Drops H y) :
    First H t u x y := by
  refine ⟨path,?_,stop⟩
  intro i l
  by_cases r : i+J ≤ t
  · refine ⟨J,p,q,true_drop p (reg.quiet i r) ?_⟩
    intro k b
    rw [← shortcut_orbit_add]
    exact lt_of_le_of_lt hy (above _ (by omega))
  refine ⟨t-i,by omega,by omega,?_⟩
  rw [← shortcut_orbit_add,Nat.add_sub_of_le l.le,path.1]
  exact above i l

/-- Each short edge must be the first available link. Its descent tests
can look H steps ahead of each traversed position. Only the final horizon
can terminate the chain without a listed row. -/
inductive Chain (D J H w x : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (s a y : ℕ) (last : ¬ Drops H y) : Chain D J H w x s a y s a y
  | advance {s a y t u z k r v : ℕ}
    (pos : 0 < k) (short : k ≤ J) (part : Path k r y v)
    (before : ∀ j < k, Drops H (orbit shortcut j y))
    (skip : ∀ j, 0 < j → j < k →
      ¬ IntegerListed D w x (s+j) (a+oddSteps j y) (orbit shortcut j y))
    (target : s+k=t ∨ IntegerListed D w x (s+k) (a+r) v)
    (tail : Chain D J H w x (s+k) (a+r) v t u z) :
    Chain D J H w x s a y t u z

theorem Chain.sound_aux (p : Chain D J H w x s a y t u z)
    (path : Path s a x y) (earlier : ∀ i < s, Drops H (orbit shortcut i x)) :
    First H t u x z := by
  induction p with
  | stop _ _ _ last => exact ⟨path,earlier,last⟩
  | @advance s a y t u z k r v _ _ part before _ _ _ ih =>
    apply ih (path.join part)
    intro i l
    rcases lt_or_ge i s with h|h
    · exact earlier i h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [shortcut_orbit_add,path.1]
    exact before j (by omega)

theorem Chain.sound (p : Chain D J H w x 0 0 x t u y) : First H t u x y :=
  p.sound_aux ⟨rfl,rfl⟩ (by simp)

theorem Chain.arrival (p : Chain D J H w x 0 0 x t u y) : Fusion.First t u x y :=
  p.sound.arrival

private theorem next_integer (hd : 40 ≤ D) (hl : 4*D ≤ J)
    (reg : Control J w x t) (h : s < t) (small : off x s ≤ 16) :
    ∃ k, 0 < k ∧ k ≤ J ∧ s+k ≤ t ∧
      (s+k=t ∨ IntegerListed D w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x)) ∧
      ∀ j, 0 < j → j < k →
        ¬ IntegerListed D w x (s+j) (oddSteps (s+j) x) (orbit shortcut (s+j) x) := by
  classical
  let P (k : ℕ) := 0 < k ∧ k ≤ J ∧ s+k ≤ t ∧
    (s+k=t ∨ IntegerListed D w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x))
  have ex : ∃ k, P k := by
    by_cases g : t ≤ s+J
    · exact ⟨t-s,by omega,by omega,by omega,Or.inl (by omega)⟩
    obtain ⟨i,l,r,e⟩ := next_listed hd hl small (reg.quiet _ (by omega))
      (fun i _ a => reg.width i (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
    exact ⟨k,by omega,by omega,by omega,Or.inr (integer_iff.mpr e)⟩
  obtain ⟨a,b,c,e⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,a,b,c,e,?_⟩
  intro j l r g
  exact Nat.find_min ex r ⟨l,by omega,by omega,Or.inr g⟩

private theorem complete_aux (hd : 40 ≤ D) (hl : 4*D ≤ J)
    (reg : Control J w x t) (h : First H t u x y)
    (hs : s ≤ t) (small : off x s ≤ 16) (N : ℕ) (room : t ≤ s+N) :
    Chain D J H w x s (oddSteps s x) (orbit shortcut s x) t u y := by
  induction N using Nat.strong_induction_on generalizing s with
  | ind N ih =>
    rcases hs.eq_or_lt with e|e
    · subst s
      rw [h.1.1,h.1.2]
      exact .stop _ _ _ h.2.2
    obtain ⟨k,pos,short,b,target,skip⟩ := next_integer hd hl reg e small
    have next : Chain D J H w x (s+k) (oddSteps (s+k) x) (orbit shortcut (s+k) x)
        t u y := by
      rcases target with q|v
      · rw [q,h.1.1,h.1.2]
        exact .stop _ _ _ h.2.2
      exact ih (t-(s+k)) (by omega) b (off_of_listed (integer_iff.mp v)) (by omega)
    rw [oddSteps_add s k,shortcut_orbit_add s k] at target next
    refine Chain.advance pos short ⟨rfl,rfl⟩ ?_ ?_ target next
    · intro j l
      rw [← shortcut_orbit_add]
      exact h.2.1 _ (by omega)
    intro j l r
    rw [← oddSteps_add,← shortcut_orbit_add]
    exact skip j l r

theorem complete (hd : 40 ≤ D) (hl : 4*D ≤ J) (reg : Control J w x t)
    (h : First H t u x y) : Chain D J H w x 0 0 x t u y := by
  have small : off x 0 ≤ 16 := by simp [off,mainTerm,oddSteps,orbit]
  exact complete_aux hd hl reg h (Nat.zero_le _) small t (by omega)

theorem chain_iff (hd : 40 ≤ D) (hl : 4*D ≤ J) (reg : Control J w x t) :
    Chain D J H w x 0 0 x t u y ↔ First H t u x y :=
  ⟨Chain.sound, complete hd hl reg⟩

/-- In particular, if H covers a full controlled jump, checking all earlier
local tests is equivalent to checking a strict record and the final window. -/
theorem chain_iff_record (hd : 40 ≤ D) (hl : 4*D ≤ J) (q : J ≤ H) (hy : 0 < y)
    (reg : Control J w x t) :
    Chain D J H w x 0 0 x t u y ↔ Fusion.First t u x y ∧ ¬ Drops H y := by
  refine ⟨fun p => ⟨p.arrival,p.sound.2.2⟩,?_⟩
  rintro ⟨p,e⟩
  apply complete hd hl reg
  apply of_record (by omega) q hy reg p.1 _ e
  intro i l
  have r := (oddSteps_mono l.le x).trans_eq p.1.2
  rw [← Periods.expand]
  exact p.2.2 _ (by omega)

end ConjectureLab.Collatz.Balanced.LocalDescent
