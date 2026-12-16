module

public import ConjectureLab.CollatzSparseDescent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An integer inequality supplying the sparse rational-form input

The geometric deduction of the input inequality is external. This
module verifies the last arithmetic reduction and exhibits the finite
set of forms as a function of the given cutoff. In particular all
forms have a nonzero first coefficient.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse

open Finset

variable {k x u t h D C X : ℕ} {c : Fin k → ℚ} {v : Fin k → ℕ}

/-- The power version of the height bound at tolerance 1/(2*h).
The second alternative also covers a vanishing full sum. -/
def IntegerBound (c : Fin k → ℚ) (h C : ℕ) : Prop :=
  ∀ x u t : ℕ, 0 < x → ∀ v : Fin k → ℕ,
    (∀ i, Smooth (v i) ∧ v i ≤ 3^u*x) → Divides c (3^u*x) t v →
      ((2^t)^h)^2 ≤ C*(x^h)^2*(3^u*x) ∨
      ∃ I : Finset (Fin k), (↑(3^u*x : ℕ) : ℚ) + ∑ i ∈ I, c i * (v i : ℚ) = 0

def IntegerInput : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (c : Fin k → ℚ) (h : ℕ), 0 < h → ∃ C, IntegerBound c h C

theorem IntegerBound.cutoff (a : IntegerBound c h C) (s : Saving h x u t)
    (ok : ∀ i, Smooth (v i) ∧ v i ≤ 3^u*x) (div : Divides c (3^u*x) t v) :
    3^u*x ≤ C ∨
    ∃ I : Finset (Fin k), (↑(3^u*x : ℕ) : ℚ) + ∑ i ∈ I, c i * (v i : ℚ) = 0 := by
  rcases a x u t s.pos v ok div with upper|eq
  · left
    have px := s.pos
    have pos : 0 < (x^h)^2 * (3^u*x) := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc
      _ = (x^h * (3^u*x))^2 := by ring
      _ ≤ ((2^t)^h)^2 := Nat.pow_le_pow_left s.bound 2
      _ ≤ C*(x^h)^2*(3^u*x) := upper
      _ = _ := by ring
  · exact .inr eq

def mask (c : Fin k → ℚ) (I : Finset (Fin k)) : Fin k → ℚ :=
  fun i => if i ∈ I then c i else 0

theorem form_mask (c : Fin k → ℚ) (I : Finset (Fin k)) (v : Fin k → ℕ) :
    form (mask c I) v = ∑ i ∈ I, c i * (v i : ℚ) := by
  simp only [form,mask,ite_mul,zero_mul,← Finset.sum_filter]
  simp

def sumPlane (c : Fin k → ℚ) (I : Finset (Fin k)) : Fin (k+1) → ℚ :=
  Fin.cons 1 (mask c I)

def pairPlane (j : Fin k) (pair : ℕ × ℕ) : Fin (k+1) → ℚ :=
  Fin.cons (↑(pair.1+1 : ℕ)) (fun i => if i=j then -(pair.2 : ℚ) else 0)

/-- All subsums with first coefficient one and the bounded pair forms. -/
def integerPlanes (c : Fin k → ℚ) (j : Fin k) (C : ℕ) :
    Finset (Fin (k+1) → ℚ) :=
  univ.image (sumPlane c) ∪ ((range C) ×ˢ (range (C+1))).image (pairPlane j)

theorem integerPlanes.first (c : Fin k → ℚ) (j : Fin k) (C : ℕ) :
    ∀ a ∈ integerPlanes c j C, a 0 ≠ 0 := by
  intro a mem
  rcases mem_union.mp mem with left|right
  · obtain ⟨I,_,rfl⟩ := mem_image.mp left
    simp [sumPlane]
  · obtain ⟨pair,_,rfl⟩ := mem_image.mp right
    simp [pairPlane]
    positivity

theorem sumPlane_value (I : Finset (Fin k)) :
    form (sumPlane c I) (point X v) =
      (X : ℚ) + ∑ i ∈ I, c i * (v i : ℚ) := by
  rw [form_point]
  simp [sumPlane,form_mask]

theorem pairPlane_value (j : Fin k) (a b : ℕ) :
    form (pairPlane j (a,b)) (point X v) =
      (↑(a+1 : ℕ) : ℚ) * X - (b : ℚ) * (v j : ℚ) := by
  rw [form_point]
  simp [form,pairPlane,ite_mul,sub_eq_add_neg]

theorem IntegerBound.planes (a : IntegerBound c h C) (j : Fin k)
    (s : Saving h x u t) (ok : ∀ i, Smooth (v i) ∧ v i ≤ 3^u*x)
    (div : Divides c (3^u*x) t v) :
    ∃ b ∈ integerPlanes c j C, form b (point (3^u*x) v) = 0 := by
  rcases a.cutoff s ok div with small|⟨I,eq⟩
  · have pos : 0 < v j := by
      obtain ⟨a,b,e⟩ := (ok j).1
      rw [e]
      positivity
    have le := (ok j).2
    refine ⟨pairPlane j (v j-1,3^u*x), mem_union.mpr (.inr (mem_image.mpr
      ⟨_,mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
        mem_range.mpr (by dsimp; omega)⟩,rfl⟩)),?_⟩
    rw [pairPlane_value, Nat.sub_add_cancel pos, mul_comm, sub_self]
  · exact ⟨sumPlane c I,mem_union.mpr (.inl (mem_image.mpr ⟨I,mem_univ _,rfl⟩)),
      by rw [sumPlane_value,eq]⟩

theorem IntegerInput.input (s : IntegerInput) : Input := by
  intro k pos c h ph
  obtain ⟨C,b⟩ := s k pos c h ph
  let j : Fin k := ⟨0,pos⟩
  refine ⟨integerPlanes c j C,?_,fun _ _ _ e _ ok div => b.planes j e ok div⟩
  intro a m eq
  exact integerPlanes.first c j C _ m (by rw [eq]; rfl)

/-- This bound skips the recursive elimination of coordinate relations. -/
theorem IntegerBound.excludes (a : IntegerBound c h C) (pk : 0 < k)
    (large : C < D) (coeff : (∑ i, |c i|) < (D : ℚ)) : Excludes h D c := by
  intro x u t s v good div
  have pd : 0 < D := by omega
  rcases a.cutoff s (good.small pd) div with small|⟨I,eq⟩
  · let j : Fin k := ⟨0,pk⟩
    have p : 0 < v j := by
      obtain ⟨r,w,e⟩ := (good j).1
      rw [e]
      positivity
    exact large.not_ge ((Nat.le_mul_of_pos_right D p).trans ((good j).2.trans small))
  · have bound := form_bound good (mask c I)
    have val : form (mask c I) v = -(↑(3^u*x : ℕ) : ℚ) := by
      rw [form_mask]
      exact eq_neg_of_add_eq_zero_right eq
    have sum : (∑ i, |mask c I i|) < (D : ℚ) := by
      refine lt_of_le_of_lt (Finset.sum_le_sum ?_) coeff
      intro i _
      by_cases hi : i ∈ I
      · simp [mask,hi]
      · simp [mask,hi]
    have pos : (0 : ℚ) < ↑(3^u*x : ℕ) := by exact_mod_cast Nat.zero_lt_of_lt s.large
    rw [val,abs_neg,abs_of_pos pos] at bound
    exact (mul_lt_mul_of_pos_right sum pos).not_ge bound

end ConjectureLab.Collatz.Sparse
