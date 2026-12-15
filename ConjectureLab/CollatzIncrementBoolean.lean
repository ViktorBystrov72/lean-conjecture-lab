module

public import ConjectureLab.CollatzIncrementWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An integer-only decision procedure for the finite window
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem score_bound (u : ¬3 ∣ z) (l : a ≤ b) (h : 0 < b) :
    score d t x z / z ≤ (a:ℝ)/b ↔ 2^t * ((b-a)*z) ≤ b*3^d*x := by
  have e : (2:ℝ)^t * (((b-a:ℕ):ℝ)*z) ≤ b*3^d*x ↔
      2^t * ((b-a)*z) ≤ b*3^d*x := by exact_mod_cast Iff.rfl
  rw [← e,Nat.cast_sub l,score]
  have p := unit_pos u
  field_simp
  constructor <;> intro q <;> linarith only [q]

def passesAt (d z a b : ℕ) : Bool :=
  if z%3=0 then true else scan (4*d) d z ((b-a)*z) (b*3^d)

theorem passesAt_iff (g : 0 < d) (l : a ≤ b) (h : 0 < b) :
    passesAt d z a b = true ↔ portion d z ≤ (a:ℝ)/b := by
  by_cases u : 3 ∣ z
  · rw [passesAt,ite_eq_left (Nat.mod_eq_zero_of_dvd u),portion,ite_eq_left u]
    exact iff_of_true rfl (by positivity)
  rw [passesAt,ite_eq_right (by omega : ¬z%3=0),scan_iff,portion_eq d u]
  constructor
  · intro e
    obtain ⟨x,p⟩ := opt_at g u
    have k : time d z ≤ 4*d := (code_bounds g (unit_residue g u)).2.1
    rw [correction_eq p,score_bound u l h]
    exact e k p.path
  intro e t x _ q
  exact (score_bound u l h).mp ((div_le_div_of_nonneg_right (largest g q) (unit_pos u).le).trans e)

def passes (z a b : ℕ) := passesAt z z a b

theorem passes_iff (l : a ≤ b) (h : 0 < b) : passes z a b = true ↔ diagonal z ≤ (a:ℝ)/b := by
  rcases Nat.eq_zero_or_pos z with rfl|g
  · rw [diagonal,ite_eq_left (by decide : 3 ∣ 0)]
    exact iff_of_true rfl (by positivity)
  exact passesAt_iff g l h

def windowCheck (m B : ℕ) : Bool :=
  decide (m ≤ B) &&
    (List.range (B+1)).all (fun z =>
      if 2 < z ∧ (z%18=2 ∨ z%18=8) then passes z 3 7 else true) &&
    (List.range ((3*B+1)/2+1)).all (fun z =>
      if B < z ∧ z%3=2 then passes z 1 (32*m+1) else true)

theorem windowCheck_iff : windowCheck m B = true ↔ Window m B := by
  simp only [windowCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨l,a⟩,b⟩
    refine ⟨l,fun z r e f => ?_,fun z r e f => ?_⟩
    · have c := a z r
      simp only [ite_eq_left (show 2 < z ∧ (z%18=2 ∨ z%18=8) from ⟨e,f⟩),
        passes_iff (by decide : 3 ≤ 7) (by decide),Nat.cast_ofNat] at c
      exact c
    have c := b z (by omega)
    simpa only [ite_eq_left (show B < z ∧ z%3=2 from ⟨r,f⟩),
      passes_iff (by omega : 1 ≤ 32*m+1) (by omega),Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_one] using c
  intro w
  refine ⟨⟨w.wide,fun z l => ?_⟩,fun z l => ?_⟩
  · split
    next h =>
      rw [passes_iff (by decide) (by decide)]
      simpa using w.inside z l h.1 h.2
    rfl
  split
  next h =>
    rw [passes_iff (by omega) (by omega)]
    simpa using w.edge z h.1 (by omega) h.2
  rfl

theorem certified : CollatzConjecture ↔ ∀ m, ∃ B, windowCheck m B = true := by
  simp only [windowCheck_iff,window_iff]

end
end ConjectureLab.Collatz.Increments
