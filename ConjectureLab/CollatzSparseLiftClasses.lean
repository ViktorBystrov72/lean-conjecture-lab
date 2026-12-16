module

public import ConjectureLab.CollatzSparseLiftEvents
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One exact event in every parent residue class

An interval of length exceeding two old moduli contains an odd
lift of the required unit. The full order of 2 modulo powers of
3 then chooses the width class and excludes the unwanted lift.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

theorem just_above {M : ℕ} (small : v < M) (t : ℕ) :
    ∃ u, u ≡ v [MOD M] ∧ t < u ∧ u ≤ t+M := by
  let p := M*(t/M)+v
  have pv : p ≡ v [MOD M] := Nat.ModEq.modulus_mul_add
  have h := Nat.mod_add_div t M
  have b := Nat.mod_lt t (show 0 < M by omega)
  rcases le_or_gt p t with lo|hi
  · exact ⟨p+M,Nat.add_modulus_modEq_iff.mpr pv,by unfold p; omega,by omega⟩
  exact ⟨p,pv,hi,by unfold p; omega⟩

theorem odd_above {M : ℕ} (small : v < M) (odd : M%2=1) (t : ℕ) :
    ∃ u, u ≡ v [MOD M] ∧ u%2=1 ∧ t < u ∧ u ≤ t+2*M := by
  obtain ⟨u,h,lo,hi⟩ := just_above small t
  by_cases o : u%2=1
  · exact ⟨u,h,o,lo,by omega⟩
  exact ⟨u+M,Nat.add_modulus_modEq_iff.mpr h,by omega,by omega,by omega⟩

theorem choose_odd {M T : ℕ} (small : v < M) (odd : M%2=1)
    (gap : 2^(k+4)*M < T) :
    ∃ u, u ≡ v [MOD M] ∧ u%2=1 ∧ T < 2^(k+3)*u ∧ 2^(k+2)*u < T := by
  obtain ⟨u,h,o,lo,hi⟩ := odd_above small odd (T/2^(k+3))
  have first := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp lo
  rw [mul_comm] at first
  refine ⟨u,h,o,first,?_⟩
  have a := Nat.mul_div_le T (2^(k+3))
  have e := Nat.mul_le_mul_left (2^(k+3)) hi
  rw [show k+4=(k+3)+1 by omega,pow_succ] at gap
  have p : 2^(k+3)*u < 2*T := by linarith only [a,e,gap]
  rw [show k+3=(k+2)+1 by omega,pow_succ] at p
  linarith only [p]

theorem base_unit (n k a s : ℕ) (gap : 2^(k+4)*3^(s+1) < 3^a) :
    ∃ u, u%2=1 ∧ 3^a < 2^(k+3)*u ∧ 2^(k+2)*u < 3^a ∧
      2^(n+k+2)*u ≡ 2^a [MOD 3^(s+1)] ∧ ¬3 ∣ u := by
  obtain ⟨v,small,eq⟩ := Routing.mod_solve (s+1) (2^(n+k+2)) 0 (Routing.pow32 _ _) (2^a)
  rw [zero_add] at eq
  have odd : 3^(s+1)%2=1 := by rw [Nat.pow_mod]; simp
  obtain ⟨u,r,o,l,h⟩ := choose_odd small odd gap
  have e := (r.mul_left _).trans eq
  refine ⟨u,o,l,h,e,?_⟩
  intro div
  have z : 2^a ≡ 0 [MOD 3] :=
    (e.symm.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero s))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right div _))
  have v := Nat.prime_three.dvd_of_dvd_pow (Nat.modEq_zero_iff_dvd.mp z)
  omega

theorem force (n k a s : ℕ) (sa : s < a) (gap : 2^(k+4)*3^(s+1) < 3^a) :
    ∃ i < Frontier.period a, Frontier.period s ∣ i ∧ Good (n+i) k a := by
  obtain ⟨u,o,l,h,base,unit⟩ := base_unit n k a s gap
  have clean : ¬3 ∣ 2^a+3^a := by
    have z : 3 ∣ 3^a := dvd_pow_self 3 (by omega)
    intro div
    have d : 3 ∣ 2^a := by omega
    have v := Nat.prime_three.dvd_of_dvd_pow d
    omega
  obtain ⟨i,lt,r⟩ := Frontier.visit a (n+k+2) unit clean
  have p := r.of_dvd (pow_dvd_pow 3 (Nat.le_succ a))
  have q := p.trans (Nat.add_modEq_left_iff.mpr (dvd_refl _))
  have t := (q.of_dvd (pow_dvd_pow 3 sa)).trans base.symm
  have enough := Nat.add_modEq_left_iff.mp ((Coalescence.phase_eq unit).mp t)
  rw [show n+k+2+i=n+i+k+2 by omega] at q r
  refine ⟨i,lt,enough,u,o,l,h,q,?_⟩
  intro bad
  have dv := Nat.add_modEq_left_iff.mp (r.symm.trans bad)
  exact (Nat.lt_irrefl a) ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp dv)

theorem period_add (s t : ℕ) :
    Frontier.period (s+t) = Frontier.period s*3^t := by
  rw [Frontier.period,Frontier.period,pow_add,mul_assoc]

theorem lift (n s : ℕ) (gap : 2^(k+4) < 3^d) :
    ∃ i < 3^(d+1), Good (n+Frontier.period s*i) k (s+(d+1)) := by
  have v := Nat.mul_lt_mul_of_pos_right gap (show 0 < (3:ℕ)^(s+1) by positivity)
  rw [← pow_add,show d+(s+1)=s+(d+1) by omega] at v
  obtain ⟨i,lt,dv,good⟩ := force n k _ s (by omega) v
  obtain ⟨j,rfl⟩ := dv
  rw [period_add] at lt
  exact ⟨j,Nat.lt_of_mul_lt_mul_left lt,good⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
