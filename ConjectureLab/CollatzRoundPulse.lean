module

public import ConjectureLab.CollatzRoundPhase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Length of the first run of odd readings away from one
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}

def Onset (x s : ℕ) : Prop := signal x s ∧ ∀ i < s, ¬signal x i

theorem Onset.unique {u : ℕ} (a : Onset x s) (b : Onset x u) : s = u :=
  le_antisymm (le_of_not_gt fun e => a.2 u e b.1) (le_of_not_gt fun e => b.2 s e a.1)

theorem increment (l : 3145728 ≤ x) : errorTerm 1 x ≤ 1/9437184 := by
  have p : (3145728:ℝ) ≤ x := by exact_mod_cast l
  have q : (0:ℝ) < x := lt_of_lt_of_le (by norm_num) p
  have v : orbit shortcut 1 x = shortcut x := rfl
  rw [error_gap,v,gap]
  by_cases e : x%2 = 0
  · have w : (2:ℝ)*shortcut x=x := by
      exact_mod_cast (show 2*shortcut x=x by rw [shortcut,ite_eq_left e]; omega)
    have r : (0:ℝ) < shortcut x := by linarith only [q,w]
    have h := congrArg log w
    rw [log_mul (by positivity) r.ne'] at h
    simp only [oddSteps,ite_eq_left e,Nat.cast_one]
    linarith only [h]
  have w : (2:ℝ)*shortcut x=3*x+1 := by
    exact_mod_cast (show 2*shortcut x=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  have r : (0:ℝ) < shortcut x := by linarith only [q,w]
  have u := log_le_sub_one_of_pos
    (by positivity : (0:ℝ) < (2*shortcut x)/(3*x))
  have a : (2:ℝ)*shortcut x/(3*x) ≤ 1+1/9437184 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [p,w]
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at u
  simp only [oddSteps,ite_eq_right e,Nat.zero_add,Nat.cast_one]
  linarith only [a,u]

theorem slow (p : 0 < x) (m : ¬ReachesOne step x) (s k : ℕ) :
    errorTerm (s+k) x ≤ errorTerm s x + k/9437184 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,error_step (s+k) 1]
    push_cast
    linarith only [ih,increment (misses (t:=s+k) p m)]

theorem inevitable (p : 0 < x) (m : ¬ReachesOne step x) (r : ¬InjectiveOrbit x) :
    ∃ s, log 3 ≤ 2*errorTerm s x := by
  obtain ⟨s,h⟩ := repeated_crosses p r
  have l := cross_floor p (lt_of_lt_of_le (by decide : 1 < 3145728) (misses p m)) h
  exact ⟨s,by linarith only [l,log_three_lt_d9,log_two_gt_d9]⟩

theorem long_run (p : 0 < x) (m : ¬ReachesOne step x) (r : ¬InjectiveOrbit x) :
    ∃ s, Onset x s ∧ 5183903 < s ∧ ∀ k < 5183903, signal x (s+k) := by
  classical
  have e := inevitable p m r
  let s := Nat.find e
  have l : log 3 ≤ 2*errorTerm s x := Nat.find_spec e
  have z : errorTerm 0 x = 0 := by simp [error_gap,gap,orbit,oddSteps]
  have b := slow p m 0 s
  rw [Nat.zero_add,z] at b
  have u : 5183903 < s := by
    by_contra! h
    have g : (s:ℝ) ≤ 5183903 := by exact_mod_cast h
    linarith only [l,b,g,log_three_gt_d9]
  have pre : ∀ i < s, 2*errorTerm i x < log 3 :=
    fun _ h => lt_of_not_ge (Nat.find_min e h)
  have a (k : ℕ) (g : k < 5183903) : signal x (s+k) := by
    have w := slow p m (s-1) (k+1)
    rw [show s-1+(k+1) = s+k by omega] at w
    have f : ((k+1:ℕ):ℝ) ≤ 5183903 := by exact_mod_cast g
    apply active p
    · linarith only [l,show errorTerm s x ≤ errorTerm (s+k) x from
        error_mono p (Nat.le_add_right _ _)]
    linarith only [pre (s-1) (by omega),w,f,log_three_gt_d9]
  exact ⟨s,⟨a 0 (by decide),fun _ h => quiet p (pre _ h)⟩,u,a⟩

end
end ConjectureLab.Collatz.Rounding
