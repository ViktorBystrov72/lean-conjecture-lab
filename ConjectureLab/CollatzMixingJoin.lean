module

public import ConjectureLab.CollatzMixingParseval
public import ConjectureLab.CollatzPositionPatches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Concatenation and its effect on the spectrum

Earlier positions contribute with an additional power of three.
Later positions shift by the whole interval reserved for the
earlier ones. This shift permutes the Fourier frequencies.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {a b c d j t s m i h : ℕ} {z : ℂ} {U V S : Sample}

theorem Primitive.shift (e : Primitive (3^a) z) (s : ℕ) :
    Primitive (3^a) (z^(2^s)) := by
  intro i
  rw [← pow_mul,e,← pow_succ]
  exact (Routing.pow32 _ _).dvd_mul_left

theorem transform_norm (S : Sample) (p : ‖z‖=1) : ‖transform S z‖ ≤ 1 := by
  apply (norm_mean _ _).trans
  apply expect_le S.has
  intro i _
  rw [norm_pow,p,one_pow]

theorem transform_one (S : Sample) : transform S 1 = 1 := by
  simp [transform,expect_const S.has]

structure Words (U : Sample) (t d : ℕ) : Prop where
  paths : ∀ i ∈ U.points, Pattern t d (U.value i)
  digit : First U

theorem packet_words (p : Bound S t b a m) (hd : 0<d) :
    Words (packet S t d) (2*(t*d)) d :=
  ⟨fun _ h => (legal p d _ h).1,fun _ h => (legal p d _ h).2 hd⟩

def join (V U : Sample) (s d : ℕ) : Sample :=
  ⟨V.Index × U.Index, V.points ×ˢ U.points, V.has.product U.has,
    fun x => 3^d*V.value x.1+2^s*U.value x.2⟩

theorem Words.join (f : Words V s j) (g : Words U t d) (hd : 0<d) (hs : 2 ∣ s) :
    Words (Mixing.join V U s d) (s+t) (j+d) where
  paths _ h := by
    obtain ⟨x,y⟩ := mem_product.mp h
    exact Patches.append (f.paths _ x) (g.paths _ y)
  digit i hi := by
    obtain ⟨_,y⟩ := mem_product.mp hi
    have v : 2^s ≡ 1 [MOD 3] := by
      obtain ⟨l,rfl⟩ := hs
      rw [pow_mul]
      exact four_eq_one l
    have r := Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_pow_self 3 hd.ne') (V.value i.1))
    have q := r.add (v.mul (g.digit i.2 y))
    rw [one_mul,zero_add] at q
    exact q

theorem join_transform (V U : Sample) (s d : ℕ) (z : ℂ) :
    transform (join V U s d) z =
      transform V (z^(3^d)) * transform U (z^(2^s)) := by
  simp only [transform,join,expect_product,expect_mul_expect,pow_add z,pow_mul z]

theorem join_le (V U : Sample) (s d i : ℕ) (p : ‖z‖=1) :
    ‖transform (join V U s d) (z^i)‖^2 ≤ ‖transform U ((z^(2^s))^i)‖^2 := by
  rw [join_transform,norm_mul,pow_right_comm z i (2^s)]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (transform_norm V (by simp [p]))

theorem join_high (w : Bound S t b c m) (h : 0<b) (s j d i : ℕ)
    (e : (z^i)^(3^(c+1))=1) (v : (z^i)^(3^(d+1)) ≠ 1) (U : Sample) :
    ‖transform (join (packet S t j) U s d) (z^i)‖^2 ≤
      ((2:ℝ)/3^m)^(2*j)*‖transform U ((z^(2^s))^i)‖^2 := by
  have r := decay w h j (z := (z^i)^(3^d))
    (by rw [pow_right_comm,e,one_pow])
    (by rw [← pow_mul,← pow_succ]; exact v)
  rw [join_transform,norm_mul,mul_pow,pow_right_comm z i (2^s),mul_comm 2 j,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) r _) (sq_nonneg _)

end
end Mixing
end ConjectureLab.Collatz
