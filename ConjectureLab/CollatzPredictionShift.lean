module

public import ConjectureLab.CollatzPredictionScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two different next digits force a nearly constant prediction

At a fixed price, two words sharing k output digits act by the same
multiplication and different translations on the remaining digits.
A difference at the next digit means that the relative translation
generates the cyclic group of all m-digit extensions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

variable {n k m x y a : ℕ} {p : ℕ → ℝ} {γ r : ℝ}

def Flat (k : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : Prop :=
  ∀ i j : ℕ, |p (x+3^k*i)-p (x+3^k*j)| ≤ γ

theorem Flat.shift (h : Flat k γ p x) (t : ℕ) : Flat k γ p (x+3^k*t) := by
  intro i j
  simpa only [mul_add,add_assoc] using h (t+i) (t+j)

open Classical in
def flag (k : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : ℝ :=
  if Flat k γ p x then 1 else 0

theorem flag_local (hp : Local (k+m) p) (γ : ℝ) : Local k (flag k γ p) := by
  intro x t
  have eq : Flat k γ p (x+3^k*t) ↔ Flat k γ p x := by
    refine ⟨fun h i j => ?_,fun h => h.shift _⟩
    have f (i : ℕ) :
        p (x+3^k*t+3^k*((3^m-1)*t+i)) = p (x+3^k*i) := by
      have pos : 0 < (3:ℕ)^m := Nat.pow_pos (by decide)
      rw [show x+3^k*t+3^k*((3^m-1)*t+i) = (x+3^k*i)+3^(k+m)*t by
        rw [pow_add,show (3:ℕ)^m=(3^m-1)+1 by omega]
        rw [Nat.add_sub_cancel]
        ring,hp _ _]
    simpa only [f] using h ((3^m-1)*t+i) ((3^m-1)*t+j)
  unfold flag
  by_cases h : Flat k γ p x
  · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun a => h (eq.mp a))]

theorem flag_nonneg (k : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : 0 ≤ flag k γ p x := by
  unfold flag
  split <;> norm_num

private theorem difference (le : x ≤ y) (h : x ≡ y [MOD 3^k])
    (ne : ¬ x ≡ y [MOD 3^(k+1)]) :
    ∃ u, ¬3 ∣ u ∧ y = x + 3^k*u := by
  obtain ⟨u,eq⟩ := h.dvd'
  refine ⟨u,?_,by omega⟩
  rintro ⟨t,rfl⟩
  apply ne
  rw [Nat.modEq_iff_dvd' le,eq,pow_succ,← mul_assoc]
  exact dvd_mul_right _ _

private theorem along_unit {u : ℕ} (unit : ¬3 ∣ u) (hp : Local (k+m) p)
    (hr : 0 < r)
    (one : ∀ i, |p (y+3^k*i) - p (y+3^k*(i+u))| ≤ 2*r) (i j : ℕ) :
    |p (y+3^k*i)-p (y+3^k*j)| ≤ 2*(3:ℝ)^m*r := by
  have steps (b : ℕ) :
      |p (y+3^k*i)-p (y+3^k*(i+u*b))| ≤ 2*(b:ℝ)*r := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.mul_succ,← Nat.add_assoc i]
      apply (abs_sub_le _ (p (y+3^k*(i+u*b))) _).trans
      push_cast
      linarith only [ih,one (i+u*b)]
  have cop : Nat.Coprime 3 u := Nat.prime_three.coprime_iff_not_dvd.mpr unit
  obtain ⟨b,hb,e⟩ := mod_solve m u i (cop.pow_left m) j
  rw [← block_congr hp y e]
  have h : (b:ℝ) ≤ 3^m := by exact_mod_cast hb.le
  exact (steps b).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num)) hr.le)

private theorem small_loss {w : Word n} (hk : 3 ≤ k) (hp : Local (k+m) p)
    (hr : 0 < r) (h : loss k m p x w < r^2) (i : ℕ) :
    |p (endpt w x+3^k*(2^price w x*i)) - walk n p (x+3^(k+n)*i)| ≤ r := by
  rw [← (affine w x i hk).2]
  have le := (loss_le (k := k) x (i%3^m) w p
    (Nat.mod_lt _ (Nat.pow_pos (by decide)) : i%3^m < 3^m)).trans h.le
  have f : Local (k+n+m) (fun z => p (endpt w z)) := by
    intro z j
    dsimp only
    rw [show k+n+m=k+m+n by omega,(affine w z j (by omega : 3 ≤ k+m)).2,hp _ _]
  have u := block_congr f x (Nat.mod_modEq i (3^m))
  rw [u,block_congr (walk_local hp n hk) x (Nat.mod_modEq i (3^m))] at le
  exact le_of_sq_le_sq (by simpa only [sq_abs] using le) hr.le


private theorem aligned {w v : Word n} (hk : 3 ≤ k) (hp : Local (k+m) p)
    (hr : 0 < r) (h : loss k m p x w < r^2) (g : loss k m p x v < r^2)
    (eq : price w x = price v x) (lo : endpt w x ≡ endpt v x [MOD 3^k])
    (hi : ¬ endpt w x ≡ endpt v x [MOD 3^(k+1)]) (le : endpt w x ≤ endpt v x) :
    Flat (k+n) (4*3^m*r) (walk n p) x := by
  obtain ⟨u,unit,split⟩ := difference le lo hi
  have one (i : ℕ) :
      |p (endpt w x+3^k*i) - p (endpt w x+3^k*(i+u))| ≤ 2*r := by
    obtain ⟨j,_,sol⟩ := mod_solve m (2^price w x) 0 (pow32 _ _) i
    rw [zero_add] at sol
    have a := small_loss hk hp hr h j
    have b := small_loss hk hp hr g j
    rw [block_congr hp _ sol] at a
    rw [← eq,block_congr hp _ sol,split,add_assoc,← mul_add,add_comm u] at b
    rw [abs_sub_le_iff] at a b ⊢
    constructor <;> linarith only [a,b]
  intro i j
  have a := small_loss hk hp hr h i
  have b := small_loss hk hp hr h j
  have c := along_unit unit hp hr one (2^price w x*i) (2^price w x*j)
  have rle : r ≤ (3:ℝ)^m*r :=
    le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  rw [abs_sub_le_iff] at a b c ⊢
  constructor <;> linarith only [a,b,c,rle]

theorem flat_of_collision {w v : Word n} (hk : 3 ≤ k) (hp : Local (k+m) p)
    (hr : 0 < r) (h : loss k m p x w < r^2) (g : loss k m p x v < r^2)
    (eq : price w x = price v x) (lo : endpt w x ≡ endpt v x [MOD 3^k])
    (hi : ¬ endpt w x ≡ endpt v x [MOD 3^(k+1)]) :
    Flat (k+n) (4*3^m*r) (walk n p) x := by
  rcases le_total (endpt w x) (endpt v x) with le | le
  · exact aligned hk hp hr h g eq lo hi le
  · exact aligned hk hp hr g h eq.symm lo.symm (fun a => hi a.symm) le

end
end Routing
end ConjectureLab.Collatz
