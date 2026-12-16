module

public import ConjectureLab.CollatzSevenCode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Total weight of windows with a restricted parity word

Distinct initial states with the same code lie in one dyadic residue
class. A sum over dyadic thresholds bounds their reciprocal weights.
The bound holds for every distribution of the initial states.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven

noncomputable section
open Finset
variable {Y T : ℕ → ℕ} {k t N y i : ℕ}

abbrev H : ℕ := 2^71

def mass (y : ℕ) : ℝ := (H:ℝ) / y

def rest (b y : ℕ) : ℝ := max 0 (mass y - 1/2^b)

theorem mass_nonneg (y : ℕ) : 0 ≤ mass y := by unfold mass; positivity

theorem mass_le (h : H ≤ y) : mass y ≤ 1 := by
  have p : (0:ℝ) < y := by exact_mod_cast (show 0 < H by decide).trans_le h
  rwa [mass,div_le_iff₀ p,one_mul,Nat.cast_le]

theorem rest_step (b y : ℕ) :
    rest (b+1) y ≤ rest b y +
      (if y < 2^(b+1)*H then (1:ℝ)/2^(b+1) else 0) := by
  by_cases c : y < 2^(b+1)*H
  · rw [ite_eq_left c,rest,rest,pow_succ]
    refine max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_
    have q := le_max_right (0:ℝ) (mass y - 1/2^b)
    have a : (1:ℝ)/2^b = 2*(1/(2^b*2)) := by field_simp
    linarith only [a,q]
  have p : (0:ℝ) < y :=
    Nat.cast_pos.mpr ((by positivity : 0 < 2^(b+1)*H).trans_le (le_of_not_gt c))
  have q : mass y ≤ 1/2^(b+1) := by
    have f : (2:ℝ)^(b+1)*H ≤ y := by exact_mod_cast le_of_not_gt c
    rw [mass,div_le_div_iff₀ p (by positivity),one_mul,mul_comm]
    exact f
  rw [ite_eq_right c,add_zero,rest,rest,max_eq_left (sub_nonpos.mpr q)]
  exact le_max_left _ _

def Good (Y T : ℕ → ℕ) (k t i : ℕ) :=
  Safe (fun j => Y (i+j)) k ∧ T (i+k)-T i = t

theorem small_count (r : Run Y T) (S : Finset ℕ) (u : Set.InjOn Y S)
    (a : ∀ i ∈ S, Good Y T k t i) (B : ℕ) :
    ((S.filter fun i => Y i < B).card:ℝ) ≤ (1 + (B:ℝ)/2^(t+1)) * size k t := by
  let R := S.filter fun i => Y i < B
  have g (i : R) := a i.val (mem_filter.mp i.property).1
  let C : R → Fin (B/2^(t+1)+1) × Code k t := fun i =>
    (⟨Y i.val/2^(t+1), Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_filter.mp i.property).2.le)⟩,
      encode (r.shift i.val) (g i).1 (g i).2)
  have inj : Function.Injective C := by
    intro i j e
    have z : Y i.val/2^(t+1) = Y j.val/2^(t+1) :=
      congrArg (fun q => q.1.val) e
    have d := times (r.shift i.val) (r.shift j.val) (g i).1 (g j).1
      (g i).2 (g j).2 (congrArg Prod.snd e)
    have f := congruent (r.shift i.val) (r.shift j.val) d
    simp only [Nat.add_zero,(g i).2] at f
    apply Subtype.ext
    apply u (mem_filter.mp i.property).1 (mem_filter.mp j.property).1
    rw [← Nat.mod_add_div (Y i.val) (2^(t+1)),← Nat.mod_add_div (Y j.val) (2^(t+1)),
      show Y i.val % 2^(t+1) = Y j.val % 2^(t+1) from f,z]
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,code_size] at h
  have f : ((B/2^(t+1):ℕ):ℝ) ≤ (B:ℝ)/2^(t+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self B (2^(t+1))
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [f]) (Nat.cast_nonneg _)

theorem capacity (r : Run Y T) (S : Finset ℕ) (u : Set.InjOn Y S)
    (a : ∀ i ∈ S, Good Y T k t i) (l : ∀ i ∈ S, H ≤ Y i) (b : ℕ) :
    ∑ i ∈ S, rest b (Y i) ≤ (1 - 1/2^b + (b:ℝ)*H/2^(t+1)) * size k t := by
  induction b with
  | zero =>
    have z (i : ℕ) (h : i ∈ S) : rest 0 (Y i) = 0 := by
      rw [rest,pow_zero,div_one,max_eq_left (sub_nonpos.mpr (mass_le (l i h)))]
    rw [sum_eq_zero z]
    norm_num
  | succ b ih =>
    let B := 2^(b+1)*H
    have h := small_count r S u a B
    have v := sum_le_sum (s:=S) (fun i _ => rest_step b (Y i))
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at v
    have f : (1:ℝ) - 1/2^b + b*H/2^(t+1) +
        (1 + (B:ℝ)/2^(t+1))*(1/2^(b+1)) =
        1 - 1/2^(b+1) + (↑(b+1:ℕ):ℝ)*H/2^(t+1) := by
      unfold B
      push_cast
      rw [pow_succ]
      field_simp
      ring
    refine v.trans ((add_le_add ih (mul_le_mul_of_nonneg_right h (by positivity))).trans ?_)
    rw [← f]
    exact le_of_eq (by ring)

theorem full_capacity (r : Run Y T) (S : Finset ℕ) (u : Set.InjOn Y S)
    (a : ∀ i ∈ S, Good Y T k t i) (l : ∀ i ∈ S, H ≤ Y i) (b : ℕ) :
    ∑ i ∈ S, rest b (Y i) ≤ (1 + (b:ℝ)*H/2^(t+1)) * size k t := by
  refine (capacity r S u a l b).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (sub_le_self _ (by positivity)) _) (Nat.cast_nonneg _)

end
end ConjectureLab.Collatz.Returns.Seven
