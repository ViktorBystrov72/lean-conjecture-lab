module

public import ConjectureLab.CollatzBalancedFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite graph for one block with bounded multipliers

The bound is imposed on the linear multiplier of every subinterval.
It follows from a test at one length L. The graph entries use projections
of the input. Each edge is computed independently of the chosen path.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners

variable {x y z d t i j a k m n M K L u v e f : ℕ}

/-- Every available length-L interval has multiplier at most one. -/
def Quiet (L x m : ℕ) : Prop :=
  ∀ i, i+L ≤ m → 3^oddSteps L (orbit shortcut i x) ≤ 2^L

/-- Every interval has multiplier at most M. -/
def Guard (M x m : ℕ) : Prop :=
  ∀ i k, i+k ≤ m → 3^oddSteps k (orbit shortcut i x) ≤ 2^k*M

theorem Quiet.guard (q : Quiet L x m) (p : 0 < L) : Guard (3^L) x m := by
  intro i k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    intro s
    by_cases w : k < L
    · exact (Nat.pow_le_pow_right (by decide : 0 < 3)
        ((oddSteps_le k _).trans w.le)).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt w)
    have u := q i (by omega)
    have v := ih r (by omega) (i+L) (by omega)
    rw [shortcut_orbit_add] at v
    rw [oddSteps_add,pow_add,pow_add,mul_assoc]
    exact Nat.mul_le_mul u v

theorem Guard.shorten (g : Guard M x m) (h : k ≤ m) : Guard M x k :=
  fun i j l => g i j (l.trans h)

theorem Guard.shift (g : Guard M x (m+1)) : Guard M (shortcut x) m :=
  fun i j l => g (i+1) j (by omega)

theorem Guard.majorant (g : Guard M x m) :
    2^m*orbit shortcut m x ≤ 3^oddSteps m x*x + 2^m*(m*M) := by
  induction m generalizing x with
  | zero => simp [orbit,oddSteps]
  | succ m ih =>
    have h := ih g.shift
    have r : 3^oddSteps m (shortcut x) ≤ 2^m*M := g.shift 0 m (by omega)
    change 2^(m+1)*orbit shortcut m (shortcut x) ≤
      3^(oddSteps m (shortcut x)+(if x%2=0 then 0 else 1))*x + 2^(m+1)*((m+1)*M)
    by_cases q : x%2=0
    · rw [ite_eq_left q,add_zero,pow_succ]
      have l : 2*shortcut x=x := by rw [shortcut,ite_eq_left q]; omega
      linarith only [h,r,congrArg (fun y => 3^oddSteps m (shortcut x)*y) l,
        Nat.zero_le (2^m*M)]
    rw [ite_eq_right q,pow_succ,pow_succ]
    have l : 2*shortcut x=3*x+1 := by rw [shortcut,ite_eq_right q]; omega
    linarith only [h,r,congrArg (fun y => 3^oddSteps m (shortcut x)*y) l,
      Nat.zero_le (2^m*M)]

def baseValue (x i u : ℕ) := (3^u*x)/2^i
def vertex (x i u e : ℕ) := baseValue x i u + e
def increase (y : ℕ) := if y%2=0 then 0 else 1

theorem Guard.vertex (g : Guard M x m) (l : m*M ≤ K) :
    ∃ e ≤ K, orbit shortcut m x = Balanced.vertex x m (oddSteps m x) e := by
  have h := g.majorant
  have t := Nat.mul_le_mul_left (2^m) l
  have w := (shortcut_envelope m x).1
  have r := Nat.div_mul_le_self (3^oddSteps m x*x) (2^m)
  rw [mul_comm] at r
  have u := Nat.lt_div_mul_add (a:=3^oddSteps m x*x) (Nat.two_pow_pos m)
  rw [mul_comm _ (2^m)] at u
  let v := baseValue x m (oddSteps m x)
  have z : v ≤ orbit shortcut m x := Nat.le_of_mul_le_mul_left (r.trans w) (Nat.two_pow_pos m)
  have s : orbit shortcut m x ≤ v + K := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left
    apply Nat.lt_of_le_of_lt h
    unfold v baseValue
    linarith only [t,u]
  refine ⟨orbit shortcut m x - v,by omega,?_⟩
  exact (Nat.add_sub_of_le z).symm

theorem increase_eq (x i : ℕ) :
    oddSteps (i+1) x = oddSteps i x + increase (orbit shortcut i x) := by
  rw [oddSteps_add]
  simp [oddSteps,increase]

/-- A layered graph with a vertex (u,e) at layer i.
The coordinate u counts odd inputs and e lies in the finite range 0..K. -/
inductive Reached (K x : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Reached K x 0 0 0
  | edge {i u e v f : ℕ}
      (prev : Reached K x i u e) (bounded : f ≤ K)
      (advance : v = u + increase (vertex x i u e))
      (value : shortcut (vertex x i u e) = vertex x (i+1) v f) :
      Reached K x (i+1) v f

theorem Reached.sound (s : Reached K x i u e) :
    Path i u x (vertex x i u e) ∧ e ≤ K := by
  induction s with
  | start => exact ⟨⟨by simp [orbit,vertex,baseValue],rfl⟩,Nat.zero_le _⟩
  | @edge i u e v f _ l h g ih =>
    obtain ⟨⟨p,t⟩,_⟩ := ih
    refine ⟨⟨?_,?_⟩,l⟩
    · rw [shortcut_orbit_add,p]
      exact g
    rw [increase_eq,p,t,h]

theorem Reached.predecessor (s : Reached K x m u e) (l : i ≤ m) :
    ∃ v f, Reached K x i v f := by
  induction s with
  | start => exact ⟨0,0,by rw [Nat.eq_zero_of_le_zero l]; exact .start⟩
  | @edge j v f w r p b a t ih =>
    rcases Nat.le_succ_iff.mp l with h|h
    · exact ih h
    subst i
    exact ⟨w,r,.edge p b a t⟩

theorem Guard.complete (g : Guard M x m) (l : m*M ≤ K) :
    ∃ e, Reached K x m (oddSteps m x) e := by
  induction m with
  | zero => exact ⟨0,.start⟩
  | succ m ih =>
    obtain ⟨e,p⟩ := ih (g.shorten (Nat.le_succ m))
      ((Nat.mul_le_mul_right _ (Nat.le_succ m)).trans l)
    obtain ⟨f,b,v⟩ := g.vertex l
    have t := p.sound.1.1
    refine ⟨f,.edge p b ?_ ?_⟩
    · rw [increase_eq,t]
    rw [← t,← v, shortcut_orbit_add]
    rfl

end ConjectureLab.Collatz.Balanced
