module

public import ConjectureLab.CollatzCompressedCarry
import Mathlib.Tactic.Positivity

/-!
# Certificates for traversing a compressed numerator

Scan B M s A a r V b u consumes s low digits of A, leaving V.
The initial and final counters are a and b, with shifted carries r,u.
All rules involve only the digits of the numerator and integer arithmetic.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Compressed

open Partners Delays

variable {B M a b s t w r u A V U x y z : ℕ}

def takeCarry (B M a r w : ℕ) : ℕ :=
  (r+shift B M+3^M*w+weight B M (a+1))/2

inductive Scan (B M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | done (A a r : ℕ) : Scan B M 0 A a r A a r
  | skip {s t w r p u A V a b : ℕ} (pos : 0 < s) (bit : w < 2^s)
      (link : Link (3^M) (shift B M) s w r p)
      (tail : Scan B M t A a p V b u) :
      Scan B M (s+t) (w+2^s*A) a r V b u
  | take {t w r u A V a b : ℕ} (bit : w < 2) (pay : a < M)
      (miss : ¬∃ p, Link (3^M) (shift B M) 1 w r p)
      (tail : Scan B M t A (a+1) (takeCarry B M a r w) V b u) :
      Scan B M (1+t) (w+2*A) a r V b u

theorem Scan.read (p : Scan B M s A a r V b u) (o : Odd B)
    (h : Frame B M a A r x) :
    b = a+oddSteps s x ∧ Frame B M b V u (orbit shortcut s x) := by
  induction p generalizing x with
  | done => exact ⟨rfl,h⟩
  | skip pos bit link tail ih =>
    obtain ⟨k,l⟩ := h.clean o link
    rw [oddSteps_add,shortcut_orbit_add,k,zero_add]
    exact ih l
  | take bit pay miss tail ih =>
    have d := h.odd o bit miss
    obtain ⟨k,l⟩ := ih (h.take bit pay d)
    have f : oddSteps 1 x = 1 := by simp [oddSteps,d]
    rw [oddSteps_add,shortcut_orbit_add,f,← add_assoc]
    exact ⟨k,l⟩

theorem exists_scan (o : Odd B) (h : Frame B M a A r x)
    (c : a+oddSteps s x ≤ M) :
    ∃ V b u, Scan B M s A a r V b u := by
  induction s generalizing A r a x with
  | zero => exact ⟨_,_,_,.done _ _ _⟩
  | succ s ih =>
    have d := Nat.mod_lt A (by decide : 0 < 2)
    have e := (Nat.mod_add_div A 2).symm
    rw [e] at h ⊢
    rw [show s+1=1+s by omega] at c ⊢
    rw [oddSteps_add 1 s] at c
    by_cases f : ∃ p, Link (3^M) (shift B M) 1 (A%2) r p
    · obtain ⟨p,k⟩ := f
      obtain ⟨g,l⟩ := Frame.clean (s:=1) o h k
      rw [g,zero_add] at c
      obtain ⟨V,b,u,v⟩ := ih l c
      exact ⟨V,b,u,.skip (s:=1) (by decide) d k v⟩
    have g := h.odd o d f
    have m : oddSteps 1 x = 1 := by simp [oddSteps,g]
    rw [m,← add_assoc] at c
    have q : a < M := by omega
    obtain ⟨V,b,u,v⟩ := ih (h.take d q g) c
    exact ⟨V,b,u,.take d q f v⟩

theorem Frame.excess (o : Odd B) (p : Frame B M M (w+2*V) r x)
    (d : w < 2) (f : ¬∃ u, Link (3^M) (shift B M) 1 w r u) :
    M < M+oddSteps (1+t) x := by
  have k := p.odd o d f
  have v : oddSteps 1 x = 1 := by simp [oddSteps,k]
  rw [oddSteps_add,v]
  omega

/-- Acceptance at the cut uses the unconsumed digits V and one division. -/
def Reading (B M A s b y : ℕ) : Prop :=
  ∃ V u, Scan B M s A 0 (3^M*(B-A%B)) V b u ∧
    u+3^M*V=weight B M b*y+shift B M

theorem reading_iff (o : Odd B) :
    Reading B M A s b y ↔
      b ≤ M ∧ b = oddSteps s (A/B) ∧ y = orbit shortcut s (A/B) := by
  have v : 0 < B := by obtain ⟨_,e⟩ := o; omega
  have h := initial v M A
  constructor
  · rintro ⟨V,u,k,e⟩
    obtain ⟨g,l⟩ := k.read o h
    exact ⟨l.cap,by simpa using g,Frame.unique v ⟨l.cap,l.room,e⟩ l⟩
  rintro ⟨cap,rfl,rfl⟩
  obtain ⟨V,b,u,k⟩ := exists_scan (s:=s) o h (by omega)
  obtain ⟨g,l⟩ := k.read o h
  rw [zero_add] at g
  subst b
  exact ⟨V,u,k,l.eq⟩

theorem none_iff (o : Odd B) :
    (¬∃ b y, Reading B M A s b y) ↔ M < oddSteps s (A/B) := by
  simp only [reading_iff o]
  constructor
  · intro h
    exact lt_of_not_ge (fun f => h ⟨_,_,f,rfl,rfl⟩)
  · rintro h ⟨_,_,c,rfl,_⟩
    omega

/-- A finite exact test. Neither convergence nor a cap on the actual
counter is assumed. A failed test excludes only hits under the budget. -/
theorem answer_iff (o : Odd B) (l : 2^s ≤ A/B) (p : A/B < 2^(s+1)) :
    (∃ u y k b, Reading B M A s u y ∧ Clock y k b ∧
      k+b ≤ 3*M+1-u ∧ t=s+k ∧ a=u+b ∧ a ≤ M) ↔ Clock (A/B) t a ∧ a ≤ M := by
  simp only [reading_iff o]
  constructor
  · rintro ⟨u,y,k,b,⟨_,rfl,rfl⟩,h,_,f,g,cap⟩
    exact ⟨(OddBudget.cut_iff l).mpr ⟨k,b,h,f,g⟩,cap⟩
  rintro ⟨h,cap⟩
  obtain ⟨k,b,e,f,g⟩ := (OddBudget.cut_iff l).mp h
  have := OddBudget.length_upper h p cap
  exact ⟨_,_,k,b,⟨by omega,rfl,rfl⟩,e,by omega,f,g,cap⟩

end ConjectureLab.Collatz.Compressed
