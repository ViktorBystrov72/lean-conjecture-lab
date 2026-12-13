module

public import ConjectureLab.CollatzProgressionPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Filling the lower block with a shifted pair

First apply a common shift to both positions. This fixes the
initial digits of the desired residue. The two remaining
parameters then solve a quadratic congruence and keep the
residue modulo m unchanged.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m E p a b h : ℕ}

theorem Turn.lower (q : Turn (m*3^E) p) (u : ¬3 ∣ m) (l : E ≤ a) (pa : 0<a) :
    Sweep (m*3^E) (m*3^(a*3)) 2 (28*(p*3^(a-E))*3^a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pa.ne'
  let A := j+1
  refine ⟨5,fun v r => ?_⟩
  obtain ⟨i,t,g⟩ := q.walk (by decide : ¬3 ∣ 5) r (A-E)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le l] at g
  obtain ⟨c,w,e⟩ := (q.more l).next
  have k : 2^(p*i)*10 ≡ 2*v [MOD 3^A] := by
    rw [show 2^(p*i)*10=2*(2^(p*i)*5) by ring]
    exact (g.of_dvd (dvd_mul_left _ m)).mul_left 2
  have wc := multiply_unit u w
  obtain ⟨z,_,f⟩ := extend k (scale_unit wc (p*i)) (A*2)
  rw [pow_mul 3 A,show 3^A*(3^A)^2=(3^A)^3 by ring] at f
  obtain ⟨x,y,h,b,eq⟩ := power_lift wc j z
  obtain ⟨pat,res⟩ := q.shifted_pair l g t h b
  refine ⟨_,pat,(Nat.modEq_and_modEq_iff_modEq_mul (coprime_three u _)).mp ⟨res,?_⟩⟩
  rw [pow_mul 3 (j+1)]
  apply Nat.ModEq.cancel_left_of_coprime
    (show Nat.Coprime ((3^A)^3) 2 from ((show Nat.Coprime 3 2 by decide).pow_left _).pow_left _)
  rw [e,show m*3^(j+1)*c=3^(j+1)*(m*c) by ring]
  apply Nat.ModEq.trans _ f
  unfold A at f
  convert eq.mul_left (2^(p*i)) using 1 <;> ring

theorem Turn.budget (q : Turn (m*3^E) p) (u : ¬3 ∣ m) (l : E ≤ 3*h) :
    Sweep (m*3^E) (m*3^(6*h+2)*3^2) 2 (2268*p*3^(4*h)) := by
  let a := max (2*h+2) E
  have g := q.lower u (show E ≤ a by unfold a; omega) (by unfold a; omega)
  apply Sweep.later (g.weaker ?_)
  · have r : a-E+a ≤ 4*h+4 := by unfold a; omega
    have t := Nat.mul_le_mul_left (28*p) (Nat.pow_le_pow_right (by decide : 0<3) r)
    rw [pow_add 3 (a-E),pow_add 3 (4*h)] at t
    linarith only [t]
  · rw [mul_assoc,← pow_add]
    exact mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by unfold a; omega))

theorem odd_prod (odd : ¬2 ∣ m) (a : ℕ) : ¬2 ∣ m*3^a := by
  exact mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨odd,
    (Nat.prime_two.coprime_iff_not_dvd.mp ((show Nat.Coprime 2 3 by decide).pow_right a))⟩)

theorem Turn.four (q : Turn (m*3^E) p) (u : ¬3 ∣ m) (odd : ¬2 ∣ m)
    (l : E ≤ 3*h) (ph : 0<h) :
    Sweep (m*3^E) (m*3^(7*h+4)) 4 (2288*p*3^(4*h)) := by
  have top := (q.more l).upper u (by omega : h+2 ≤ 3*h)
  rw [show 2*(3*h)+2=6*h+2 by omega] at top
  have d : m*3^E ∣ m*3^(6*h+2)*3^2 := by
    rw [mul_assoc,← pow_add]
    exact mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (by omega))
  have g := top.join (q.budget u l) (odd_prod odd _) d
  rw [mul_assoc m,← pow_add,mul_assoc m,← pow_add,
    show 6*h+2+h+2=7*h+4 by omega] at g
  apply g.later
  have f := Nat.pow_le_pow_right (by decide : 0<3) (show 3*h-E+h ≤ 4*h by omega)
  rw [pow_add 3 (3*h-E)] at f
  linarith only [Nat.mul_le_mul_left (20*p) f]

end
end Progressions
end ConjectureLab.Collatz
