module

public import ConjectureLab.CollatzDigitTransition
import Mathlib.Tactic.Positivity

/-!
# Reading a trajectory from its rational-base digits

The machine recognizes the count constraint at aligned block endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

variable {H K x y z i j h h' e e' n w a b u d v r X Y : ℕ}

def feed (b a H v d h e : ℕ) : Option (ℕ × ℕ) :=
  let r := residue b a v d h e
  let u := oddSteps b r
  let h' := h+u-a
  if a ≤ h+u ∧ h+u ≤ a + 2*H then
    some (h',carryNumerator H u (intercept b r) d h' e / 2^b)
  else none

/-- Only the state and the digit determine the transition. -/
theorem feed_eq (iv : inverse b a H v) (state : Frame H K h e X z)
    (t : 3^a*X = 2^b*Y + d) :
    feed b a H v d h e =
      if a ≤ h+oddSteps b z ∧ h+oddSteps b z ≤ a+2*H then
        some (h+oddSteps b z-a,carryNumerator H (oddSteps b z) (intercept b z)
          d (h+oddSteps b z-a) e / 2^b)
      else none := by
  simp only [feed,residue_eq iv state.eq t,(shortcut_digit_split b z).1,intercept_mod]

def run (b a H v x : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (H,0)
  | i+1 => (run b a H v x i).bind fun p => feed b a H v (digit b a x i) p.1 p.2

def stays (b a H x n : ℕ) : Prop :=
  ∀ j ≤ n, a*j ≤ H+oddSteps (b*j) x ∧ H+oddSteps (b*j) x ≤ a*j+2*H

theorem stays_mono (p : stays b a H x n) (l : j ≤ n) :
    stays b a H x j := fun k g => p k (g.trans l)

theorem stays_succ (s : stays b a H x n)
    (c : H+oddSteps (b*n) x=a*n+h) :
    stays b a H x (n+1) ↔
    a ≤ h+oddSteps b (orbit shortcut (b*n) x) ∧
    h+oddSteps b (orbit shortcut (b*n) x) ≤ a+2*H := by
  have g := oddSteps_add (b*n) b x
  constructor
  · intro r
    have t := r (n+1) le_rfl
    rw [Nat.mul_succ,Nat.mul_succ] at t
    omega
  intro r i l
  rcases (Nat.le_succ_iff.mp l) with f|f
  · exact s i f
  subst i
  rw [Nat.mul_succ,Nat.mul_succ]
  omega

structure Reading (b a H K x i h e : ℕ) : Prop where
  within : stays b a H x i
  count : H + oddSteps (b*i) x = a*i+h
  frame : Frame H K h e (cut b a x i) (orbit shortcut (b*i) x)

theorem capacity.pos (p : capacity b a H K) : 0 < K := by
  by_contra! u
  rw [Nat.eq_zero_of_le_zero u] at p
  unfold capacity at p
  rw [Nat.mul_zero,Nat.mul_zero] at p
  have t := Nat.two_pow_pos b
  omega

theorem simulate (bound : capacity b a H K) (iv : inverse b a H v)
    (x n : ℕ) :
    (∃ h e, run b a H v x n=some (h,e) ∧ Reading b a H K x n h e) ∨
    (run b a H v x n=none ∧ ¬stays b a H x n) := by
  induction n with
  | zero =>
    have g : stays b a H x 0 := by
      intro j l
      rw [Nat.eq_zero_of_le_zero l, Nat.mul_zero, Nat.mul_zero]
      simp only [oddSteps]
      omega
    refine .inl ⟨H,0,rfl,g,by simp [oddSteps],?_⟩
    rw [cut_zero,Nat.mul_zero,orbit]
    exact ⟨by omega,Nat.mul_pos (by positivity) bound.pos,by simp⟩
  | succ n ih =>
    rcases ih with ⟨h,e,f,s⟩|⟨f,l⟩
    · rw [run,f,Option.bind_some]
      dsimp only
      rw [feed_eq iv s.frame (digit_eq b a x n)]
      split
      · rename_i g
        let u := oddSteps b (orbit shortcut (b*n) x)
        have h' : h+u=a+(h+u-a) := by unfold u; omega
        have l : h+u-a ≤ 2*H := by unfold u; omega
        have r := frame_next bound s.frame (digit_eq b a x n) (digit_bound b a x n)
          (intercept_eq b (orbit shortcut (b*n) x)) (intercept_bound _ _) h' l
        refine .inl ⟨_,_,rfl,(stays_succ s.within s.count).mpr g,?_,?_⟩
        · have p := s.count
          rw [Nat.mul_succ,Nat.mul_succ,oddSteps_add]
          omega
        rw [Nat.mul_succ,shortcut_orbit_add]
        exact r
      rename_i g
      exact .inr ⟨rfl,fun k => g ((stays_succ s.within s.count).mp k)⟩
    exact .inr ⟨by rw [run,f]; rfl, fun k => l (stays_mono k (Nat.le_succ _))⟩

theorem run_iff (bound : capacity b a H K) (iv : inverse b a H v) :
    run b a H v x n = some (h,e) ↔ Reading b a H K x n h e := by
  rcases simulate bound iv x n with ⟨i,j,f,r⟩|⟨f,l⟩
  · rw [f,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact r
    intro g
    have hi : i=h := Nat.add_left_cancel (r.count.symm.trans g.count)
    subst i
    exact ⟨rfl,Nat.add_left_cancel (r.frame.eq.symm.trans g.frame.eq)⟩
  rw [f]
  exact iff_of_false (by simp) fun p => l p.within

theorem run_none (bound : capacity b a H K) (iv : inverse b a H v) :
    run b a H v x n = none ↔ ¬stays b a H x n := by
  rcases simulate bound iv x n with ⟨i,j,f,r⟩|⟨f,l⟩
  · rw [f]
    exact iff_of_false (by simp) (fun p => p r.within)
  exact iff_of_true f l

end ConjectureLab.Collatz.Diagonal
