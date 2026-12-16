module

public import ConjectureLab.CollatzCompressedScan
public import ConjectureLab.CollatzDelayExamples
public import ConjectureLab.CollatzDyadicMinContinuation
import Mathlib.Tactic.Positivity

/-!
# A first visit at 2^160+111 ordinary steps

The numeral 2^(2^160+1) never needs to be expanded. Prove the
statement for every odd binary shift and specialize symbolically.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Compressed

open Partners Delays

variable {k M : ℕ}

theorem first41 : Clock 41 69 40 := by
  obtain ⟨t,d,c,f,g⟩ := OddBudget.suffix twenty_seven (by decide : 1 ≤ 70)
  change 41 = 1+d at g
  rw [show t=69 by omega,show d=40 by omega] at c
  exact c

theorem sample_path (o : Odd k) :
    Path k 1 (2^k*41/3) 41 ∧ 2^(k+3) ≤ 2^k*41/3 ∧ 2^k*41/3 < 2^(k+3+1) := by
  have pos : 0 < k := by obtain ⟨_,e⟩ := o; omega
  have d : 2^k*41%3=1 := by
    obtain ⟨j,rfl⟩ := o
    rw [pow_add,pow_mul,pow_one,Nat.mul_mod,Nat.mul_mod ((2^2)^j) 2 3,Nat.pow_mod]
    rw [show (2:ℕ)^2%3=1 by decide,one_pow]
    decide
  have g : 3*(2^k*41/3)+1=2^k*41 := by omega
  refine ⟨DyadicMin.gap_path pos g,?_⟩
  have := Nat.two_pow_pos k
  rw [pow_succ 2 (k+3),pow_add,show (2:ℕ)^3=8 by decide]
  omega

theorem sample_clock (o : Odd k) : Clock (2^k*41/3) (k+69) 41 := by
  obtain ⟨p,l,_⟩ := sample_path o
  have s := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k 3)).trans l
  refine (OddBudget.cut_iff s).mpr ⟨69,40,?_,rfl,?_⟩
  · rw [p.1]
    exact first41
  rw [p.2]

theorem sample_read (o : Odd k) :
    Reading 3 M (2^k*41) (k+3) 3 47 ↔ 3 ≤ M := by
  have p := (sample_path o).1
  rw [reading_iff (by decide : Odd (3:ℕ)),oddSteps_add,shortcut_orbit_add,p.1,p.2]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl,rfl⟩⟩

theorem sample_bound (o : Odd k) :
    (∃ t d, Clock (2^k*41/3) t d ∧ d ≤ M) ↔ 41 ≤ M := by
  have p := sample_clock o
  refine ⟨?_,fun h => ⟨_,_,p,h⟩⟩
  rintro ⟨t,d,c,h⟩
  rw [(p.unique c).2]
  exact h

theorem astronomical (N : ℕ) (e : N=2^160+1) :
    Arrival (2^N*41/3) (2^160+111) := by
  have o : Odd N := by
    rw [e,Nat.odd_iff]
    decide
  have c := (sample_clock o).first.2
  rw [show 2^160+111=N+69+41 by omega]
  exact c

end ConjectureLab.Collatz.Compressed
