module

public import ConjectureLab.CollatzMixingInversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform inverse clock from short exponential sums

At depth d it suffices to control the dth power of a single
Fourier bound. Every allowed exponent tuple gives a genuine
pattern, with distinct positions in the required order.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {a b c d k m t u v : ℕ} {S : Sample}

theorem small_power (h : c+d ≤ m*d) :
    ((2:ℝ)/3^m)^d ≤ 1/((3^c:ℕ):ℝ) := by
  push_cast
  rw [div_pow,← pow_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    (2:ℝ)^d*3^c ≤ 3^d*3^c := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) d) (by positivity)
    _ ≤ 3^(m*d) := by
      rw [← pow_add,add_comm d c]
      exact pow_le_pow_right₀ (by norm_num) h

theorem represent (p : Bound S t b a m) (hb : 0 < b) (hd : 0 < d)
    (h : c ≤ a) (s : c+d ≤ m*d) (e : v ≡ 1 [MOD 3]) :
    ∃ w, Pattern (2*(t*d)) d w ∧ w ≡ v [MOD 3^(c+1)] := by
  have q (z : ℂ) (f : z^(3^c*3)=1) (g : z^3 ≠ 1) :
      ‖transform (packet S t d) z‖ ≤ 1/((3^c:ℕ):ℝ) := by
    rw [← pow_succ] at f
    exact (decay p hb d (lower_order f (Nat.succ_le_succ h)) g).trans (small_power s)
  obtain ⟨i,hi,j⟩ := inversion (by positivity : 0 < (3:ℕ)^c)
    (fun i hi => (legal p d _ hi).2 hd) q e
  rw [← pow_succ] at j
  exact ⟨_,(legal p d _ hi).1,j⟩

theorem both_classes (hd : 0 < d)
    (f : ∀ v, v ≡ 1 [MOD 3] → ∃ w, Pattern t d w ∧ w ≡ v [MOD 3^(a+d)]) :
    Cover a d (t+1) := by
  intro v hv
  by_cases h : v%3=1
  · obtain ⟨w,p,g⟩ := f v h
    exact ⟨_,p.later (by omega),g⟩
  obtain ⟨u,_,q⟩ := Routing.mod_solve (a+d) 2 0 (Routing.pow32 _ 1) v
  rw [zero_add] at q
  have l : 2*u%3=v%3 := q.of_dvd (dvd_pow_self 3 (by omega))
  have e : u%3=1 := by omega
  obtain ⟨w,p,g⟩ := f u e
  exact ⟨_,translate p,(g.mul_left 2).trans q⟩

/-- k differencing steps, an exponent block of size 3^b and
a decay bound 2/3^m per odd position. -/
theorem cover (hb : 0 < b) (hd : 0 < d) (depth : 2^k*m ≤ b)
    (precision : a+d+2^(k+1)*m ≤ (k+1)*b+k+2*m+1)
    (count : a+d+d ≤ m*d+1) :
    Cover a d (2*((k+1)*3^b*d)+1) := by
  obtain ⟨c,S,h,p⟩ := sample k b m depth
  apply both_classes hd
  intro v e
  obtain ⟨q,hq⟩ : ∃ q, a+d=q+1 := ⟨a+d-1,by omega⟩
  rw [hq]
  exact represent p hb hd (by omega) (by omega) e

theorem clock_bound {D : ℕ} (hb : 0 < b) (hd : 0 < d) (depth : 2^k*m ≤ b)
    (precision : a+d+2^(k+1)*m ≤ (k+1)*b+k+2*m+1)
    (count : a+d+d ≤ m*d+1) (le : d ≤ D) :
    Positions.clock a D+d ≤ worst D+2*((k+1)*3^b*d)+1 := by
  have g := cover hb hd depth precision count
  have f := (clock_le (by omega : 0 < D)).mpr (g.splice hd le)
  have l := (worst_bounds D).1
  omega

end
end Mixing
end ConjectureLab.Collatz
