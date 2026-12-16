module

public import ConjectureLab.CollatzReturnExamples

/-!
# Individual traces from the finite searches

All times are ordinary times. An exit records the number of odd inputs
strictly before that time. The claims concern the displayed starts only.
Maximality within the enumerated set is a separate computation.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Delays

/-- First odd exit, first descent, maximum up to arrival and first arrival. -/
structure Trace (x e d z f y p peak a : ℕ) : Prop where
  band : ∀ i < e, orbit step i x % 2 = 1 →
    x ≤ orbit step i x ∧ 10*orbit step i x ≤ 31*x
  exitAt : orbit step e x = z ∧ z%2 = 1 ∧ (z < x ∨ 31*x < 10*z)
  oddSteps : (counts e x).2 = d
  before : ∀ i < f, x ≤ orbit step i x
  descent : orbit step f x = y ∧ y < x
  top : orbit step p x = peak ∧ p ≤ a
  upper : ∀ i ≤ a, orbit step i x ≤ peak
  first : Arrival x a

private def right (x e f peak i v : ℕ) : Prop :=
  (i < e → v%2 = 1 → x ≤ v ∧ 10*v ≤ 31*x) ∧ (i < f → x ≤ v) ∧ v ≤ peak ∧ 1 < v

private instance (x e f peak i v : ℕ) : Decidable (right x e f peak i v) :=
  by unfold right; infer_instance

private def check (x e f peak : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => decide (v = 1)
  | a+1, i, v => decide (right x e f peak i v) && check x e f peak a (i+1) (step v)

variable {x e d z f y p peak a i v : ℕ}

private theorem checked (h : check x e f peak a i v = true) :
    orbit step a v = 1 ∧ ∀ j < a, right x e f peak (i+j) (orbit step j v) := by
  induction a generalizing v i with
  | zero => simpa [check,orbit] using h
  | succ a ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨g,b⟩ := ih h.2
    refine ⟨g,?_⟩
    intro j l
    cases j with
    | zero => exact h.1
    | succ j => rw [orbit,show i+(j+1)=i+1+j by omega]; exact b j (by omega)

private theorem verify (h : check x e f peak a 0 x = true)
    (b : e ≤ a ∧ f ≤ a ∧ 1 ≤ peak)
    (c : orbit step e x = z ∧ z%2 = 1 ∧ (z < x ∨ 31*x < 10*z))
    (o : (counts e x).2 = d) (s : orbit step f x = y ∧ y < x)
    (t : orbit step p x = peak ∧ p ≤ a) : Trace x e d z f y p peak a := by
  obtain ⟨u,r⟩ := checked h
  simp only [zero_add] at r
  refine ⟨fun j l => (r j (by omega)).1 l,c,o,fun j l => (r j (by omega)).2.1 l,
    s,t,?_,u,fun j l => (r j l).2.2.2⟩
  intro j l
  rcases l.eq_or_lt with rfl|l
  · rw [u]; exact b.2.2
  exact (r j l).2.2.1

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

theorem long_band :
    Trace 15480987123419007410171 202 78 11954655217515084247859
      202 11954655217515084247859 108 137740889804232199670404 759 := by
  apply verify <;> decide +kernel

theorem late_descent :
    Trace 4542633222632124383995 130 51 16185346676056522108655
      706 3676394339584491293887 272 141885379059624694939284916 1300 := by
  apply verify <;> decide +kernel

theorem late_arrival :
    Trace 7222367648215189479419 130 50 4288867949463786790355
      130 4288867949463786790355 108 64260459518989193208196 1704 := by
  apply verify <;> decide +kernel

/-- A smaller start reaches the common value in just one ordinary step. -/
theorem early_partner :
    let n := 4542633222632124383995
    let u := 3453457177832849714407
    let z := 10360371533498549143222
    0 < u ∧ u < n ∧ u%2 = 1 ∧ orbit step 32 n = 4*u+1 ∧
      orbit step 35 n = z ∧ orbit step 1 u = z := by decide +kernel

theorem direct_partners :
    10320658082279338273447 < 15480987123419007410171 ∧
    orbit step 2 10320658082279338273447 = 15480987123419007410171 ∧
    4814911765476792986279 < 7222367648215189479419 ∧
    orbit step 2 4814911765476792986279 = 7222367648215189479419 := by decide +kernel

end ConjectureLab.Collatz.Returns
