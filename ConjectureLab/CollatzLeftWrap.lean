module

public import ConjectureLab.CollatzLeftCalibration
public import ConjectureLab.CollatzReturnClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An interior digit test for a wrap

Every transition between consecutive high visits contains either zero
or one signal. On an actual shortcut segment this count is precisely
the wrap bit. The two endpoint words are never signals.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

open Transitions

theorem separate_table : ∀ u ∈ Tally.words, ∀ v ∈ codes, 95 ≤ u ∧ u ≤ 891 ∧
    242 ≤ v ∧ v ≤ 7346 ∧ ∀ i : Fin 4, u/3^i.val ≠ v ∧ v/3^i.val ≠ u := by decide +kernel

theorem disjoint (m : Tally.Visit x) : ¬Signal x := by
  rintro ⟨b,r⟩
  obtain ⟨a,l⟩ := m
  obtain ⟨lo,hi,low,high,tab⟩ := separate_table _ l _ r
  rcases le_total a b with le|le
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have e : x/3^a/3^d=x/3^(a+d) := by rw [pow_add,Nat.div_div_eq_div_mul]
    by_cases lt : d<4
    · exact (tab ⟨d,lt⟩).1 e
    have bound := (prefix_iff.mp e).1
    have u := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
      (show 4 ≤ d by omega)) low).trans bound
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    have e : x/3^b/3^d=x/3^(b+d) := by rw [pow_add,Nat.div_div_eq_div_mul]
    by_cases lt : d<4
    · exact (tab ⟨d,lt⟩).2 e
    have bound := (prefix_iff.mp e).1
    have u := (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
      (show 4 ≤ d by omega)) lo).trans bound
    omega

variable {s t : Slot} {M : ℕ}

theorem visit_clock (walk : ∀ i < p, Allowed (X i) (X (i+1))) (hi : ∀ i ≤ p, 1225 ≤ X i)
    (l : Mark (X 0) s a) (r : Mark (X p) t b) :
    index s+p = 19*Tally.visits X p+27*signals X p+index t := by
  have f := calibration l (by have := hi 0 (Nat.zero_le _); omega)
  have g := calibration r (by have := hi p le_rfl; omega)
  have e := (parameters walk hi).1
  omega

theorem one_clock (f : Hop M X p s t a b) (le : 1225 ≤ M) :
    index s+p = 19+27*signals X p+index t := by
  have e := visit_clock f.walk (fun i li => le.trans (f.high i li)) f.first f.last
  rwa [f.once,mul_one] at e

theorem signal_le (f : Hop M X p s t a b) (le : 8192 ≤ M) : signals X p ≤ 1 := by
  have e := one_clock f (by omega)
  have l := f.short le
  have lt := (phase_table s).1
  omega

theorem carry_eq (f : Hop 8192 (Tally.path x) p s t a b) :
    signals (Tally.path x) p = ReturnRotation.carry (word s) (word t) := by
  have e := one_clock f (by decide)
  have g : ReturnRotation.place (word s)+p = 19+27*ReturnRotation.carry (word s) (word t)+
      ReturnRotation.place (word t) := (ReturnRotation.rows _ f.true_graph).1
  have table : ∀ i : Slot, ReturnRotation.place (word i) = index i := by decide +kernel
  rw [table,table] at g
  omega

theorem signal_one (v : Tally.Visit (X 0)) :
    signals X p = 1 ↔ ∃! i, 0 < i ∧ i < p ∧ Signal (X i) := by
  classical
  unfold signals
  rw [card_eq_one]
  have mem (i : ℕ) : i ∈ (range p).filter (fun i => Signal (X i)) ↔
      0 < i ∧ i < p ∧ Signal (X i) := by
    rw [mem_filter,mem_range]
    exact ⟨fun h => ⟨Nat.pos_of_ne_zero (fun e => disjoint v (e ▸ h.2)),h⟩,And.right⟩
  constructor
  · rintro ⟨i,e⟩
    exact ⟨i,(mem i).mp (by rw [e]; simp),fun j h =>
      mem_singleton.mp (by rw [← e]; exact (mem j).mpr h)⟩
  · rintro ⟨i,hi,uniq⟩
    refine ⟨i,?_⟩
    ext j
    rw [mem,mem_singleton]
    exact ⟨uniq j,fun e => e.symm ▸ hi⟩

theorem wrap_detected (f : Hop 8192 (Tally.path x) p s t a b) :
    ReturnRotation.carry (word s) (word t) = 1 ↔
      ∃! i, 0 < i ∧ i < p ∧ Signal (Tally.path x i) := by
  rw [← carry_eq f,signal_one f.first.visit]

end
end CutPairs
end ConjectureLab.Collatz
