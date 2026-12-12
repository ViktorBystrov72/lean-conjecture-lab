module

public import ConjectureLab.CollatzDefectResidues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzMersenne

/-!
# Doubling on the units modulo powers of three

The progression of powers of four supplies all the residues congruent
to one modulo three. It also gives the return time by comparing two
successive exponents in the progression.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Frontier
open Finset

noncomputable section

open Partners

variable {h x v p : ℕ}

def period (h : ℕ) := 2*3^h

theorem period_pos (h : ℕ) : 0 < period h := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem power_returns (h : ℕ) : 2^period h ≡ 1 [MOD 3^(h+1)] := by
  obtain ⟨E,_,all⟩ := four_power_progression h 0
  obtain ⟨s,hs⟩ := all 0
  obtain ⟨t,ht⟩ := all 1
  simp only [mul_zero,add_zero,mul_one,pow_add 4] at hs ht
  rw [period,pow_mul]
  change 4^(3^h) % 3^(h+1) = 1 % 3^(h+1)
  have a : 4^E % 3^(h+1) = 1 % 3^(h+1) := by rw [hs,Nat.add_mul_mod_self_left]
  have b : (4^E*4^(3^h)) % 3^(h+1) = 1 % 3^(h+1) := by rw [ht,Nat.add_mul_mod_self_left]
  rw [Nat.mul_mod,a,← Nat.mul_mod,one_mul] at b
  exact b

private theorem power_one (h x : ℕ) (c : x%3=1) :
    ∃ k, 2^k ≡ x [MOD 3^(h+1)] := by
  obtain ⟨E,_,all⟩ := four_power_progression h (x/3)
  obtain ⟨s,hs⟩ := all 0
  rw [mul_zero,add_zero,show 1+3*(x/3)=x by omega] at hs
  refine ⟨2*E,?_⟩
  rw [pow_mul]
  change 4^E % 3^(h+1) = x % 3^(h+1)
  rw [hs,Nat.add_mul_mod_self_left]

theorem power_hit (h : ℕ) (u : ¬3 ∣ x) :
    ∃ k, 2^k ≡ x [MOD 3^(h+1)] := by
  by_cases c : x%3=1
  · exact power_one h x c
  obtain ⟨k,hk⟩ := power_one h (2*x) (by omega)
  have le := period_pos h
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show k+period h ≠ 0 by omega)
  have e : 2^(k+period h) ≡ 2*x [MOD 3^(h+1)] := by
    rw [pow_add 2]
    exact (hk.mul (power_returns h)).trans (by rw [mul_one])
  rw [hl,pow_succ' 2] at e
  exact ⟨l,Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_left _) e⟩

theorem hit (h : ℕ) (u : ¬3 ∣ x) (a : ¬3 ∣ v) :
    ∃ k, 2^k*x ≡ v [MOD 3^(h+1)] := by
  have cop := (Nat.prime_three.coprime_iff_not_dvd.mpr u).pow_left (h+1)
  obtain ⟨i,_,hi⟩ := Routing.mod_solve _ _ 0 cop v
  rw [zero_add,mul_comm] at hi
  have ok : ¬3 ∣ i := by
    have e := Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero h)) hi
    intro dvd
    exact a ((Nat.modEq_zero_iff_dvd.mp (e.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd x)))))
  obtain ⟨k,hk⟩ := power_hit h ok
  exact ⟨k,(hk.mul_right x).trans hi⟩

theorem reduce_exp (h k : ℕ) (hp : 2^p ≡ 1 [MOD 3^(h+1)]) :
    2^k ≡ 2^(k%p) [MOD 3^(h+1)] := by
  conv_lhs => rw [← Nat.div_add_mod k p,pow_add,pow_mul]
  have h' := (hp.pow (k/p)).mul_right (2^(k%p))
  simpa only [one_pow,one_mul] using h'

/-- A complete traversal from any given unit, after any initial delay. -/
theorem visit (h b : ℕ) (u : ¬3 ∣ x) (a : ¬3 ∣ v) :
    ∃ k < period h, 2^(b+k)*x ≡ v [MOD 3^(h+1)] := by
  have unit : ¬3 ∣ 2^b*x := by
    intro c
    rcases Nat.prime_three.dvd_mul.mp c with e | e
    · have := Nat.prime_three.dvd_of_dvd_pow e
      omega
    · exact u e
  obtain ⟨i,hi⟩ := hit h unit a
  refine ⟨i%period h,Nat.mod_lt _ (period_pos h),?_⟩
  rw [Nat.add_comm b,pow_add 2,mul_assoc]
  exact ((reduce_exp h i (power_returns h)).symm.mul_right _).trans hi


/-- An increasing enumeration of the positive units below 3^(h+1)
is obtained by evaluating this function below period h. -/
def code (i : ℕ) := i+1+i/2

theorem code_unit (i : ℕ) : ¬3 ∣ code i := by unfold code; omega

theorem code_lt {i : ℕ} (lt : i < period h) : code i < 3^(h+1) := by
  unfold period at lt
  rw [pow_succ]
  unfold code
  omega

theorem code_inj : Function.Injective code := by
  intro i j e
  unfold code at e
  omega

theorem period_min (pos : 0 < p) (ret : 2^p ≡ 1 [MOD 3^(h+1)]) :
    period h ≤ p := by
  have sub : (range (period h)).image code ⊆
      (range p).image (fun k => 2^k % 3^(h+1)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hk⟩ := power_hit h (code_unit j)
    refine mem_image.mpr ⟨k%p,mem_range.mpr (Nat.mod_lt _ pos),?_⟩
    have v : 2^(k%p) ≡ code j [MOD 3^(h+1)] := (reduce_exp h k ret).symm.trans hk
    exact Eq.trans v (Nat.mod_eq_of_lt (code_lt (mem_range.mp hj)))
  have n := (card_le_card sub).trans card_image_le
  rwa [card_image_of_injective _ code_inj,card_range,card_range] at n

theorem period_dvd (ret : 2^p ≡ 1 [MOD 3^(h+1)]) : period h ∣ p := by
  have a := (reduce_exp h p (power_returns h)).symm.trans ret
  apply Nat.dvd_of_mod_eq_zero
  by_contra ne
  exact (Nat.mod_lt p (period_pos h)).not_ge (period_min (Nat.pos_of_ne_zero ne) a)

end
end Frontier
end ConjectureLab.Collatz
