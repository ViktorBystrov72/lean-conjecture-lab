module

public import ConjectureLab.CollatzReturnTimes
public import ConjectureLab.CollatzContactFilter
public import ConjectureLab.CollatzShortMeetings

/-!
# Consequences for a hypothetical counterexample

The verified prefix is an explicit parameter. For the least counterexample
itself no computation is needed to obtain a prefix ending at that start.
The conditions on *all* later values are separate from those on the least
start, which need not itself be periodic.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Contacts Histories

variable {x y H i j k : ℕ}

def Verified (H : ℕ) : Prop := ∀ n, 0 < n → n < H → ReachesOne step n

theorem later (p : 0 < x) (m : ¬ ReachesOne step x) (i : ℕ) :
    0 < orbit step i x ∧ ¬ ReachesOne step (orbit step i x) := by
  induction i generalizing x with
  | zero => exact ⟨p,m⟩
  | succ i ih =>
    exact ih (x:=step x) (by rw [step]; split <;> omega)
      (fun ⟨j,r⟩ => m ⟨j+1,r⟩)

theorem Verified.high (v : Verified H) (p : 0 < x) (m : ¬ ReachesOne step x) (k : ℕ) :
    High H x k := by
  intro i _
  obtain ⟨a,b⟩ := later p m i
  exact le_of_not_gt fun l => b (v _ a l)

/-- The time difference need not be measured from the original start. -/
theorem Verified.spaced (v : Verified (2^71)) (p : 0 < x) (m : ¬ ReachesOne step x)
    (s : i < j) (l : j < i+186265759595) :
    orbit step i x+10890332518 < orbit step j x ∨
    orbit step j x+10890332518 < orbit step i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le s.le
  rw [travel]
  exact ((v.high p m (i+k)).part (i:=i) (j:=k) le_rfl).separation (by omega) (by omega)

/-- For y = 4z+1 with z odd, y and z meet at 3z+1. -/
theorem Verified.long_gap (v : Verified H) (m : ¬ ReachesOne step y)
    (l : y ≤ 4*H) : y%8 ≠ 5 := by
  intro e
  let z := y/4
  have a : y = 4*z+1 := by unfold z; omega
  have o : z%2 ≠ 0 := by unfold z; omega
  have eq : orbit shortcut 3 y = orbit shortcut 1 z := by
    simp only [orbit,shortcut,ite_eq_right o]
    split_ifs <;> omega
  exact m (reachesOne_of_shortcut_meeting eq (v z (by omega) (by omega)))

/-- The two depth-20 classes exclude both members even on the next
doubling beyond the one-step inverse test. -/
theorem Verified.rows (v : Verified H) (m : ¬ ReachesOne step y) (l : y < 8*H) :
    ¬ Blocked y ∧ ¬ Blocked (y+1) := by
  refine ⟨fun b => m (b.coverage v l.le).1, fun b => ?_⟩
  exact m (by simpa using (b.coverage v (by omega)).2)

/-- If the odd input y is at most four times the verified limit,
its next odd input must follow after one or two divisions. -/
theorem Verified.short (v : Verified H) (m : ¬ ReachesOne step y)
    (o : y%2 = 1) (l : y ≤ 4*H) :
    ∃ g z : ℕ, (g=1 ∨ g=2) ∧ z%2=1 ∧ 3*y+1 = 2^g*z := by
  have a := v.long_gap m l
  by_cases b : y%4 = 1
  · exact ⟨2,(3*y+1)/4,Or.inr rfl,by omega,by omega⟩
  exact ⟨1,(3*y+1)/2,Or.inl rfl,by omega,by omega⟩

theorem least_verified (h : LeastMiss x) : Verified x := fun n p l => h.past n l p

private theorem down (h : LeastMiss x) (k : ℕ) : x ≤ orbit shortcut k x := by
  by_contra! a
  exact h.miss (reachesOne_of_shortcut_meeting (k:=k) (l:=0) rfl
    (h.past _ a (shortcut_positive h.pos k)))

private theorem low_bits (h : LeastMiss x) :
    x%32 = 7 ∨ x%32 = 15 ∨ x%32 = 27 ∨ x%32 = 31 := by
  have bound := h.large
  have d₁ := down h 1
  have d₂ := down h 2
  have d₄ := down h 4
  have d₅ := down h 5
  have o : x%2 ≠ 0 := by
    intro e
    simp [orbit,shortcut,e] at d₁
    omega
  have a : x%4 ≠ 1 := by
    intro e
    simp only [orbit,shortcut,ite_eq_right o] at d₂
    split_ifs at d₂ <;> omega
  have b : x%16 ≠ 3 := by
    intro e
    simp only [orbit,shortcut,ite_eq_right o] at d₄
    split_ifs at d₄ <;> omega
  by_contra! e
  simp only [orbit,shortcut,ite_eq_right o] at d₅
  split_ifs at d₅ <;> omega

private theorem low_trits (h : LeastMiss x) : x%3 ≠ 2 ∧ x%9 ≠ 4 := by
  have a := h.large
  constructor
  · intro e
    let y := (2*x-1)/3
    have q : orbit shortcut 0 x = orbit shortcut 1 y := by
      simp only [orbit,shortcut,y]
      split <;> omega
    exact h.miss (reachesOne_of_shortcut_meeting q (h.past _ (by unfold y; omega)
      (by unfold y; omega)))
  intro e
  let z := (8*x-5)/9
  have q : orbit shortcut 0 x = orbit shortcut 3 z := by
    simp only [orbit,shortcut,z]
    split_ifs <;> omega
  exact h.miss (reachesOne_of_shortcut_meeting q (h.past _ (by unfold z; omega)
    (by unfold z; omega)))

/-- An obstruction at the smallest failing start, with necessary conditions
also on every member of its forward orbit. -/
theorem least_profile (h : LeastMiss x) :
    (x%32 = 7 ∨ x%32 = 15 ∨ x%32 = 27 ∨ x%32 = 31) ∧ x%3 ≠ 2 ∧ x%9 ≠ 4 ∧
    ∀ i, let y := orbit step i x
         x ≤ y ∧ (y ≤ 4*x → y%8 ≠ 5) ∧ (y < 8*x → ¬ Blocked y ∧ ¬ Blocked (y+1)) := by
  obtain ⟨a,b⟩ := low_trits h
  refine ⟨low_bits h,a,b,fun i => ?_⟩
  have v := least_verified h
  have m := (later h.pos h.miss i).2
  exact ⟨v.high h.pos h.miss i i le_rfl,v.long_gap m,v.rows m⟩

end ConjectureLab.Collatz.Returns
