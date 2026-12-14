module

public import ConjectureLab.CollatzQueryTranslation

/-!
# Encoding each start as a unit and a bit

The extra bit distinguishes the two injections. They change the two
clock readings by the same amounts even for the starts 1 and 2.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

variable {x y D E : ℕ}

theorem liftCore_zero (D : ℕ) : liftCore D 0 = 0 := by
  induction D with
  | zero => rfl
  | succ D ih => simp [liftCore,ih]

theorem liftCore_stable (l : x ≤ D) (h : D ≤ E) :
    liftCore D x = liftCore E x := by
  induction D generalizing E x with
  | zero =>
    have z : x = 0 := by omega
    subst x
    rw [liftCore_zero,liftCore_zero]
  | succ D ih =>
    cases E with
    | zero => omega
    | succ E =>
      rw [liftCore,liftCore,ih (show x/2 ≤ D by omega) (by omega : D ≤ E)]

theorem liftCore_spec (p : 0 < x) (w : 3 ∣ x) (l : x ≤ D) :
    4*x ≤ liftCore D x ∧ liftCore D x ≤ 5*x ∧
      ¬3 ∣ liftCore D x ∧ Translation x (liftCore D x) 2 0 := by
  induction D generalizing x with
  | zero => omega
  | succ D ih =>
    rw [liftCore]
    split
    · obtain ⟨a,b,c,t⟩ := ih (x := x/2) (by omega) (by omega) (by omega)
      refine ⟨by omega,by omega,by omega,?_⟩
      have u := t.double (by omega)
      rwa [show 2*(x/2)=x by omega] at u
    exact ⟨by omega,by omega,by omega,odd_translation (by omega) (by omega)⟩

def code (x : ℕ) := if 3 ∣ x then 1 else 0

def target (x : ℕ) := if 3 ∣ x then liftCore x x else 4*x

theorem code_lt (x : ℕ) : code x < 3 := by unfold code; split <;> decide

theorem target_spec (p : 0 < x) :
    4*x ≤ target x ∧ target x ≤ 5*x ∧ ¬3 ∣ target x ∧ Translation x (target x) 2 0 := by
  rw [target]
  split
  · exact liftCore_spec p (by assumption) le_rfl
  exact ⟨le_rfl,by omega,by omega,power_translation 2 x⟩

theorem decode (a : target x = target y) (b : code x = code y) : x = y := by
  unfold target at a
  unfold code at b
  split at a <;> split at a
  · apply liftCore_inj (max x y)
    rwa [← liftCore_stable le_rfl (le_max_left _ _),
      ← liftCore_stable le_rfl (le_max_right _ _)]
  · split_ifs at b
  · split_ifs at b
  omega

end ConjectureLab.Collatz.Census
