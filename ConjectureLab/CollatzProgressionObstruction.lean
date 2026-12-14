module

public import ConjectureLab.CollatzProgressionStrip
public import ConjectureLab.CollatzRunArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Arbitrarily long initial failures on every progression

One subprogression makes the output after the fixed binary
prefix begin with a specified run of odd steps. No positive
saving to the same progression is possible during this run,
regardless of how many halvings are requested.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M m r d n a b k j t D : ℕ}

theorem ToClass.later (g : ToClass M b d k n) (l : d ≤ j) :
    ToClass M b j k n := by
  obtain ⟨y,q,e⟩ := g
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨y,q,by rw [grow_add,grow_add d u y,e,grow_scale]⟩

theorem run_read (s : 2^(D+1) ∣ n+1) : Read D n D (orbit shortcut D n) := by
  have g := oddSteps_run s
  have h := oddSteps_run ((Nat.pow_dvd_pow 2 (show D ≤ D+1 by omega)).trans s)
  have f := restore D n
  rw [h] at f
  refine ⟨f,fun v => ?_⟩
  rw [oddSteps_add,h] at g
  have w : oddSteps 1 (orbit shortcut D n)=0 := by
    rw [oddSteps,ite_eq_left (Nat.mod_eq_zero_of_dvd v)]
    rfl
  omega

theorem run_fails (s : 2^(D+1) ∣ n+1) (hk : 0<k) :
    ¬ToClass M b D k n := by
  rintro ⟨y,_,e⟩
  have f := divisible (oddSteps_le D y)
  have g : 2^(k+D) ∣ orbit grow D n := by
    rw [pow_add,e]
    exact Nat.mul_dvd_mul_left _ f
  have := (run_read s).div_iff.mp g
  omega

theorem obstruction (odd : ¬2 ∣ m) (a r D : ℕ) :
    ∃ i < 2^(D+1), ∀ n, n ≡ 2^r*m*i+a [MOD 2^r*m*2^(D+1)] →
      n ≡ a [MOD 2^r*m] ∧ ∀ d ≤ oddSteps r a+D, ∀ k, 0<k → ¬ToClass (2^r*m) a d k n := by
  let A := m*3^(oddSteps r a)
  have h : (2^(D+1)).Coprime A :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (odd_prod odd _)).pow_left _
  obtain ⟨i,l,u⟩ := solve (Nat.two_pow_pos _) h (Out r a+1) 0
  let c := 2^r*m*i+a
  have run : 2^(D+1) ∣ Out r c+1 := by
    unfold c
    rw [strip_add (Nat.ModEq.refl a),add_assoc,add_comm _ (Out r a+1)]
    exact Nat.modEq_zero_iff_dvd.mp u
  refine ⟨i,l,fun n e => ?_⟩
  have q := (e.of_dvd (dvd_mul_right _ _)).trans (shifted (Nat.ModEq.refl a) i)
  refine ⟨q,fun d ld k hk g => ?_⟩
  rw [mul_assoc (2^r) m] at e
  have v := (strip e).2
  have dv : 2^(D+1) ∣ m*2^(D+1)*3^oddSteps r c :=
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have run' : 2^(D+1) ∣ Out r n+1 := ((v.add_right 1).dvd_iff dv).mpr run
  exact run_fails run' hk ((strip_test q).mp (g.later ld))

theorem fails_block (pm : 0<M) (a N : ℕ) :
    ∃ c, ∀ n, n ≡ c [MOD M*2^(N+1)] →
      n ≡ a [MOD M] ∧ ∀ d ≤ N, ∀ k, 0<k → ¬ToClass M a d k n := by
  obtain ⟨r,m,odd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pm.ne' 2 (by decide)
  obtain ⟨i,_,f⟩ := obstruction odd a r N
  exact ⟨_,fun n e => ⟨(f n e).1,fun d l => (f n e).2 d (by omega)⟩⟩

end
end Progressions
end ConjectureLab.Collatz
