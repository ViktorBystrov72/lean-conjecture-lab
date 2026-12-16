module

public import ConjectureLab.CollatzSixShort
public import ConjectureLab.CollatzRunArrival

/-!
# Six affine codes one step past the binary split

Let x+3 = 2^n c with c odd. After n+1 steps the last coordinate
2Y+1-3^a c keeps track of which side of the split a start came from.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners

variable {x y v t c a b r n k m d f : ℕ}

structure Code (t c x a b : ℕ) : Prop where
  count : oddSteps t x = a
  value : 2*orbit shortcut t x + 1 = 3^a*c + b

theorem Code.agree (p : Code t c x a b) (q : Code t c y d f) (h : Meet t x y) :
    a=d ∧ b=f := by
  have e := p.count.symm.trans (h.2.trans q.count)
  have u := p.value
  rw [h.1,e,q.value] at u
  exact ⟨e,(Nat.add_left_cancel u).symm⟩

private theorem unit (o : c%2=1) (a : ℕ) : (3^a*c)%2=1 := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ',mul_assoc]; omega

private theorem left_code (p : Path t a x v) (h : v+1=2^r*(3^a*c)) (o : c%2=1) :
    Code (t+r+1) c x (a+r) 0 := by
  have dv : 2^r ∣ v+1 := ⟨_,h⟩
  have w := shortcut_odd_run dv
  rw [h,mul_left_comm (3^r)] at w
  have u := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) w
  rw [← mul_assoc,← pow_add,add_comm r] at u
  have e : orbit shortcut r v % 2 = 0 := by have := unit o (a+r); omega
  constructor
  · rw [oddSteps_add,oddSteps_add t r,shortcut_orbit_add,p.1,p.2,oddSteps_run dv]
    simp [oddSteps,e]
  rw [shortcut_orbit_add,shortcut_orbit_add t r,p.1]
  simp [orbit,shortcut,e]
  omega

theorem left (h : k+1=2^r*c) (o : c%2=1) :
    Code (3+r+1) c (8*k+5) (1+r) 0 ∧ Code (3+r+1) c (8*k+6) (2+r) 0 ∧
      Code (3+r+1) c (8*k+7) (3+r) 0 := by
  obtain ⟨p,q,s⟩ := paths_five k
  refine ⟨left_code p ?_ o,left_code q ?_ o,left_code s ?_ o⟩ <;>
    rw [mul_left_comm,← h] <;> norm_num <;> omega

theorem middle (n : ℕ) (o : c%2=1) :
    Code (n+1) c (2^n*c) 1 2 := by
  have p := halves n c
  constructor
  · rw [oddSteps_add,p.1,p.2]
    simp [oddSteps,o]
  rw [shortcut_orbit_add,p.1]
  simp [orbit,shortcut,o]
  omega

private theorem right_one (p : Path n a x 1) (o : c%2=1) :
    Code (n+1) c (2^n*c+x) a 2 := by
  have e : (3^a*c+1)%2=0 := by have := unit o a; omega
  constructor
  · rw [oddSteps_add,oddSteps_affine,orbit_shortcut_affine,p.1,p.2]
    simp [oddSteps,e]
  rw [shortcut_orbit_add,orbit_shortcut_affine,p.1,p.2]
  simp [orbit,shortcut,e]
  omega

private theorem right_two (p : Path n a x 2) (o : c%2=1) :
    Code (n+1) c (2^n*c+x) (a+1) 8 := by
  have e : (3^a*c+2)%2=1 := by have := unit o a; omega
  constructor
  · rw [oddSteps_add,oddSteps_affine,orbit_shortcut_affine,p.1,p.2]
    simp [oddSteps,e]
  rw [shortcut_orbit_add,orbit_shortcut_affine,p.1,p.2,pow_succ',mul_assoc]
  simp [orbit,shortcut,e]
  omega

private theorem two_laps (m : ℕ) : Path (2*m) m 2 2 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    exact ih.join (show Path 2 1 2 2 from ⟨rfl,rfl⟩)

theorem right (o : c%2=1) (n : ℕ) :
    (∃ m, n=2*m ∧ Code (n+1) c (2^n*c+1) m 2 ∧ Code (n+1) c (2^n*c+2) (m+1) 8) ∨
    (∃ m, n=2*m+1 ∧ Code (n+1) c (2^n*c+1) (m+2) 8 ∧ Code (n+1) c (2^n*c+2) m 2) := by
  let m := n/2
  have p : Path (2*m) m 1 1 := ⟨(one_laps m).2,(one_laps m).1⟩
  have q := two_laps m
  rcases (show n=2*m ∨ n=2*m+1 by unfold m; omega) with e|e
  · left
    refine ⟨m,e,?_,?_⟩ <;> rw [e]
    · exact right_one p o
    exact right_two q o
  right
  refine ⟨m,e,?_,?_⟩ <;> rw [e]
  · exact right_two (p.join (show Path 1 1 1 2 from ⟨rfl,rfl⟩)) o
  exact right_one (q.join (show Path 1 0 2 1 from ⟨rfl,rfl⟩)) o

end ConjectureLab.Collatz.Six
