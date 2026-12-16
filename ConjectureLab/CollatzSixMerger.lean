module

public import ConjectureLab.CollatzCoalescenceVisits
public import ConjectureLab.CollatzDelayExamples

/-!
# A forced equal-clock meeting in a triple

A common value greater than two rules out a previous visit to one.
The triple is preserved while its first entry is odd, and two of the
three branches coalesce two steps after the first even entry.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners Delays

variable {x y z t i j a b d r q v : ℕ}

def Joined (t x y : ℕ) := Meet t x y ∧ 2 < orbit shortcut t x

theorem Joined.symm (h : Joined t x y) : Joined t y x := by
  exact ⟨⟨h.1.1.symm,h.1.2.symm⟩,h.1.1 ▸ h.2⟩

theorem Joined.transfer (p : 0 < y) (h : Joined t x y) (c : Clock x i d) :
    Clock y i d := by
  obtain ⟨j,b,g⟩ := exists_clock p (reachesOne_of_shortcut_meeting
    h.1.1.symm ⟨i+d,c.first.2.1⟩)
  have l : t < i := lt_of_not_ge fun le => h.2.not_ge (c.late le)
  have m : t < j := lt_of_not_ge fun le => h.symm.2.not_ge (g.late le)
  have e : Meet (min i j) x y := by
    obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (le_min l.le m.le)
    rw [w]
    exact h.1.advance k
  obtain ⟨rfl,rfl⟩ := Coalescence.same_if_meet c g e
  exact g

theorem Joined.clocks (p : 0 < x) (s : 0 < y) (h : Joined t x y) :
    Clock x i d ↔ Clock y i d := ⟨h.transfer s,h.symm.transfer p⟩

theorem Joined.arrivals (p : 0 < x) (s : 0 < y) (h : Joined t x y) :
    Arrival x j ↔ Arrival y j := by
  rw [Arrival,Arrival,first_iff p,first_iff s]
  simp_rw [h.clocks p s]

theorem Joined.of_paths (l : Path t a x v) (m : Path t b y v) (e : a=b) (g : 2 < v) :
    Joined t x y := ⟨⟨l.1.trans m.1.symm,l.2.trans (e.trans m.2.symm)⟩,l.1.symm ▸ g⟩

theorem half (e : x = 2*y) : Path 1 0 x y := by
  subst x
  simp [Partners.Path,orbit,oddSteps,shortcut]

theorem rise (o : x%2=1) (e : 3*x+1=2*y) : Path 1 1 x y := by
  simp [Partners.Path,orbit,oddSteps,shortcut,o]
  omega

private theorem finish (p : 4 ≤ v) (even : v%2=0)
    (l : Path t a x v) (m : Path t (a+1) y (3*v+2)) (h : Path t (a+2) z (9*v+8)) :
    Joined (t+2) x y ∨ Joined (t+2) y z := by
  let u := v/2
  have e : v=2*u := by unfold u; omega
  have l' := l.join (half e)
  have m' := m.join (half (show 3*v+2=2*(3*u+1) by omega))
  have h' := h.join (half (show 9*v+8=2*(9*u+4) by omega))
  rcases Nat.mod_two_eq_zero_or_one u with f|f
  · right
    exact Joined.of_paths (m'.join (rise (by omega) (show 3*(3*u+1)+1=2*((9*u+4)/2)
      by omega))) (h'.join (half (by omega))) (by omega) (by omega)
  left
  exact Joined.of_paths (l'.join (rise f (show 3*u+1=2*((3*u+1)/2) by omega)))
    (m'.join (half (by omega))) (by omega) (by omega)

/-- The starting count may already be positive. Only the consecutive
differences and the three affine positions matter. -/
theorem triple (p : 4 ≤ v) (eq : v+1=2^r*q) (o : q%2=1)
    (l : Path t a x v) (m : Path t (a+1) y (3*v+2)) (h : Path t (a+2) z (9*v+8)) :
    Joined (t+r+2) x y ∨ Joined (t+r+2) y z := by
  induction r generalizing t a q v with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    exact finish p (by omega) l m h
  | succ r ih =>
    rw [pow_succ,mul_right_comm] at eq
    let w := (3*v+1)/2
    have e : 3*v+1=2*w := by unfold w; omega
    have wq : w+1=2^r*(3*q) := by rw [mul_left_comm]; omega
    rw [show t+(r+1)=t+1+r by omega]
    exact ih (by omega : 4 ≤ w) wq (by omega) (l.join (rise (by omega) e))
      (m.join (rise (by omega) (by omega))) (h.join (rise (by omega) (by omega)))

end ConjectureLab.Collatz.Six
