module

public import ConjectureLab.CollatzRoughWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A return of a power of two with a nonzero ternary digit

Starting from an odd modulus, take a short return of a power of
four. Include all factors of three in the difference from one.
This gives a modulus at most three times the square of the
original modulus and a return with a nonzero next digit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M m p i x y : ℕ}

/-- Increasing a position by p preserves its contribution modulo M
and moves it by a nonzero digit modulo 3M. -/
structure Turn (M p : ℕ) : Prop where
  step : 0 < p
  base : 3 ∣ M
  next : ∃ c, ¬3 ∣ c ∧ 2^p = 1+M*c

theorem Turn.returns (h : Turn M p) : 2^p ≡ 1 [MOD M] := by
  obtain ⟨c,_,e⟩ := h.next
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

theorem Turn.repeats (h : Turn M p) (i : ℕ) : 2^(p*i) ≡ 1 [MOD M] := by
  rw [pow_mul]
  simpa only [one_pow] using h.returns.pow i

theorem Turn.cube (h : Turn M p) : Turn (M*3) (p*3) := by
  obtain ⟨c,u,e⟩ := h.next
  obtain ⟨z,rfl⟩ := h.base
  refine ⟨by have := h.step; omega,by exact dvd_mul_left _ _,
    c+3*(z*c^2+z^2*c^3),by omega,?_⟩
  rw [pow_mul,e]
  ring

theorem Turn.lift (h : Turn M p) (a : ℕ) : Turn (M*3^a) (p*3^a) := by
  induction a with
  | zero => simpa
  | succ a ih => rw [pow_succ,← mul_assoc,← mul_assoc]; exact ih.cube

theorem short_return (u : ¬2 ∣ m) : ∃ i, 0 < i ∧ i ≤ m ∧ 4^i ≡ 1 [MOD m] := by
  have p : 0 < m := by omega
  have maps : Set.MapsTo (fun i => 4^i%m) (range (m+1)) (range m) :=
    fun i _ => mem_range.mpr (Nat.mod_lt _ p)
  obtain ⟨i,a,j,b,q,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range m).card < (range (m+1)).card) maps
  have g (i j : ℕ) (l : i < j) (k : j ∈ range (m+1)) (f : 4^i ≡ 4^j [MOD m]) :
      ∃ n, 0 < n ∧ n ≤ m ∧ 4^n ≡ 1 [MOD m] := by
    have t := mem_range.mp k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l.le
    refine ⟨n,by omega,by omega,?_⟩
    have c : m.Coprime 4 := (Nat.prime_two.coprime_iff_not_dvd.mpr u).symm.pow_right 2
    apply Nat.ModEq.cancel_left_of_coprime (c.pow_right i)
    rw [← pow_add,mul_one]
    exact f.symm
  rcases lt_or_gt_of_ne q with l|l
  · exact g i j l b e
  · exact g j i l a e.symm

theorem stride (u : ¬2 ∣ m) :
    ∃ p e, p ≤ 2*m ∧ 3^e ≤ 3*m ∧ Turn (m*3^e) p := by
  obtain ⟨i,l,b,w⟩ := short_return u
  have g : 1 < (4:ℕ)^i := Nat.pow_lt_pow_right (m := 0) (by decide) l
  obtain ⟨q,eq⟩ := (Nat.modEq_iff_exists_eq_add g.le).mp w.symm
  have np : q ≠ 0 := by intro t; rw [t,mul_zero] at eq; omega
  obtain ⟨e,c,k,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd np 3 (by decide)
  have v : 2^(2*i)=1+m*3^e*c := by rw [pow_mul,mul_assoc m]; exact eq
  have t : 3 ∣ m*3^e := by
    have r : 4^i ≡ 1 [MOD 3] := by
      simpa only [one_pow] using (show 4 ≡ 1 [MOD 3] from rfl).pow i
    rw [eq,← mul_assoc] at r
    have t : 3 ∣ m*3^e*c := by simpa using (Nat.modEq_iff_dvd' (by omega)).mp r.symm
    exact (Nat.prime_three.dvd_mul.mp t).resolve_right k
  refine ⟨2*i,e,by omega,?_,by exact ⟨by omega,t,c,k,v⟩⟩
  cases e with
  | zero => simp; omega
  | succ e =>
    have r : 2^(2*i) ≡ 1 [MOD 3^(e+1)] := by
      rw [v,mul_comm m, mul_assoc]
      exact Nat.add_mul_mod_self_left _ _ _
    have d := Nat.le_of_dvd (show 0<2*i by omega) (period_dvd r)
    unfold period at d
    rw [pow_succ]
    omega

end
end Progressions
end ConjectureLab.Collatz
