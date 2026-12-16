module

public import ConjectureLab.CollatzBalancedGuard
public import ConjectureLab.CollatzBalancedSchedule
import Mathlib.Tactic.Positivity

/-!
# A bounded graph test for the scheduled forecast

The test checks every length-L multiplier from pairs of reachable
vertices. It has no path or orbit supplied as an extra input.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Delays Finset Real

variable {x y z d t i j a k m n M K L u v e f h : ℕ}
variable {as : List ℕ} {A : ℕ → ℕ} {C : ℝ}

def meter (K L x m : ℕ) : Prop :=
  ∀ i u e v f, i+L ≤ m → Reached K x i u e → Reached K x (i+L) v f →
    3^v ≤ 3^u * 2^L

theorem meter_iff (r : Reached K x m u e) : meter K L x m ↔ Quiet L x m := by
  constructor
  · intro t i l
    obtain ⟨v,f,p⟩ := r.predecessor l
    obtain ⟨w,g,s⟩ := r.predecessor (show i ≤ m by omega)
    have a := t _ _ _ _ _ l s p
    rw [← p.sound.1.2,← s.sound.1.2,oddSteps_add,pow_add] at a
    exact Nat.le_of_mul_le_mul_left a (by positivity)
  intro q i _ _ _ _ l s p
  rw [← p.sound.1.2,← s.sound.1.2,oddSteps_add,pow_add]
  exact Nat.mul_le_mul_left _ (q i l)

def budget (L a : ℕ) := 2*a*3^L

def graph (L a x y : ℕ) : Prop :=
  (∃ e, Reached (budget L a) x (2*a) a e ∧ vertex x (2*a) a e = y) ∧
    meter (budget L a) L x (2*a)

theorem graph_iff (p : 0 < L) :
    graph L a x y ↔ Path (2*a) a x y ∧ Quiet L x (2*a) := by
  constructor
  · rintro ⟨⟨e,r,rfl⟩,g⟩
    exact ⟨r.sound.1,(meter_iff r).mp g⟩
  rintro ⟨t,q⟩
  obtain ⟨e,r⟩ := (q.guard p).complete (K:=budget L a) le_rfl
  rw [t.2] at r
  exact ⟨⟨e,r,r.sound.1.1.symm.trans t.1⟩,(meter_iff r).mpr q⟩

def careful (L a x _ : ℕ) := Quiet L x (2*a)

def parallelScan (L x i : ℕ) : List ℕ → Prop
  | [] => True
  | a::as =>
    0 < a ∧ ¬3 ∣ read x i ∧ thin a (read x i) (read x (i+a)) ∧
    graph L a (read x i) (read x (i+a)) ∧ parallelScan L x (i+a) as

theorem parallelScan_iff (p : 0 < L) :
    parallelScan L x i as ↔ scan (careful L) x i as := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih =>
    rw [parallelScan,scan,ih,graph_iff p,piece_iff]
    unfold careful
    tauto

theorem parallelScan.arrival (s : parallelScan L x 0 as) (p : 0 < L)
    (l : 0 < x) (g : forecast x = as.sum) : Arrival x (3*as.sum) :=
  ((parallelScan_iff p).mp s).arrival l g

theorem graph_count (c : 0 ≤ C) (p : 0 < h) (l : h ≤ d) (k : 0 < L)
    (ok : ∀ a, h ≤ a → a < 2*h → Uniform (careful L) A a)
    (rate : ∀ a, h ≤ a → a < 2*h →
      (4/3:ℝ)^a*exp (-C*√((a:ℝ)*log a)) ≤ A a) :
    ∃ S : Finset ℕ, (4/3:ℝ)^d * exp (-C*d*√(log (2*h)/h)) ≤ S.card ∧
      ∀ x ∈ S, ¬3 ∣ x ∧ parallelScan L x 0 (schedule d h) ∧
        forecast x=d ∧ Arrival x (3*d) := by
  obtain ⟨S,b,g⟩ := analytic_bound c p l ok rate
  exact ⟨S,b,fun x t => ⟨(g x t).1,(parallelScan_iff k).mpr (g x t).2.1,
    (g x t).2.2⟩⟩

end ConjectureLab.Collatz.Balanced
