module

public import ConjectureLab.CollatzHeightDeficit
public import ConjectureLab.CollatzHeightDecode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An injective code for a window below a ceiling

A position at which the folded grid attains its minimum and the
list of levels determine all the division counts. Two different
starts with the same counts are separated at the last odd input
by a multiple of 2 * 3^(n-1). Equal last levels force both final
values into a common interval of length at most M/2.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Real

variable {M n i j : ℕ} {Y Z T U : ℕ → ℕ}

/-- All indices lie in one complete turn of the grid. -/
theorem Run.tick_span (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (u : i < 665) (v : j < 665) (p : Y i ≤ M) (q : Y j ≤ M) :
    tick M Y T i - tick M Y T j < 665 := by
  have a : 0 < Y i := by have := r.odd i; omega
  have b : 0 < Y j := by have := r.odd j; omega
  have l := (folded_bounds a p).1.trans_lt (folded_bounds b q).2
  have s := log_lt_log (by unfold folded; positivity : (0:ℝ) < folded M (Y i))
    (Nat.cast_lt.mpr l)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by unfold folded; positivity)] at s
  have e := r.folded_grid h M u v
  by_contra! z
  have f : 666 ≤ tick M Y T i - tick M Y T j := by
    by_contra! t
    have same := tick_unique (M:=M) (Y:=Y) (T:=T) u v
      (by rw [show tick M Y T i - tick M Y T j = 665 by omega])
    subst j
    omega
  have g : (666:ℝ) ≤ (tick M Y T i:ℝ) - tick M Y T j := by exact_mod_cast f
  have t := mul_le_mul_of_nonneg_right g (by linarith only [pitch_bounds.1] : 0 ≤ pitch)
  have d : 665*pitch = log 2 := by unfold pitch; ring
  linarith only [s,e,t,d,pitch_bounds.1]

def Pivot (M n : ℕ) (Y T : ℕ → ℕ) (k : Fin n) : Prop :=
  ∀ i < n, 0 ≤ tick M Y T i - tick M Y T k ∧ tick M Y T i - tick M Y T k < 665

theorem Run.pivot (r : Run Y T) (h : ∀ k, 2^71 ≤ orbit step k (Y 0))
    (p : 0 < n) (l : n ≤ 665) (b : ∀ i < n, Y i ≤ M) :
    ∃ k : Fin n, Pivot M n Y T k := by
  obtain ⟨k,s,f⟩ := exists_min_image (range n) (tick M Y T) ⟨0,mem_range.mpr p⟩
  have v := mem_range.mp s
  refine ⟨⟨k,v⟩,fun i u => ⟨sub_nonneg.mpr (f i (mem_range.mpr u)),?_⟩⟩
  exact r.tick_span h (u.trans_le l) (v.trans_le l) (b i u) (b k v)

theorem Pivot.times {k : Fin n} (a : Pivot M n Y T k) (b : Pivot M n Z U k)
    (r : Run Y T) (s : Run Z U) (e : ∀ i < n, tier M (Y i) = tier M (Z i)) :
    ∀ i < n, T i = U i := by
  have g (i : ℕ) (l : i < n) : T i + U k = U i + T k := by
    have u := a i l
    have v := b i l
    unfold tick at u v
    rw [e _ l,e _ k.isLt] at u
    omega
  have f := g 0 (by have := k.isLt; omega)
  rw [r.zero,s.zero] at f
  intro i l
  have := g i l
  omega

theorem Run.endpoint_gap (r : Run Y T) (s : Run Z U)
    (e : ∀ i ≤ n, T i = U i) (a : Y 0 < Z 0) :
    Y n + 2*3^n ≤ Z n := by
  obtain ⟨b,d⟩ := r.difference s e a n le_rfl
  have f : 2 ∣ Z n-Y n := by have := r.odd n; have := s.odd n; omega
  have g := ((show Nat.Coprime 2 3 by decide).pow_right n).mul_dvd_of_dvd_of_dvd f d
  have := Nat.le_of_dvd (by omega) g
  omega

private theorem endpoint_collision (r : Run Y T) (s : Run Z U)
    (e : ∀ i ≤ n, T i = U i) (a : Y 0 < Z 0)
    (p : Y n ≤ M) (q : Z n ≤ M) (t : tier M (Y n) = tier M (Z n)) :
    4*3^n < M := by
  have y : 0 < Y n := by have := r.odd n; omega
  have z : 0 < Z n := by have := s.odd n; omega
  have l := (folded_bounds y p).2
  have u := (folded_bounds z q).1
  unfold folded at l u
  rw [t] at l
  have g := Nat.mul_le_mul_left (2^tier M (Z n)) (r.endpoint_gap s e a)
  rw [Nat.mul_add] at g
  have f := Nat.le_mul_of_pos_left (2*3^n) (Nat.two_pow_pos (tier M (Z n)))
  omega

theorem Run.pivot_decode {k : Fin n} (r : Run Y T) (s : Run Z U) (w : M ≤ 4*3^(n-1))
    (a : Pivot M n Y T k) (b : Pivot M n Z U k)
    (p : ∀ i < n, Y i ≤ M) (q : ∀ i < n, Z i ≤ M)
    (e : ∀ i < n, tier M (Y i) = tier M (Z i)) : Y 0 = Z 0 := by
  have l : n-1 < n := by have := k.isLt; omega
  have f := a.times b r s e
  rcases lt_trichotomy (Y 0) (Z 0) with g|g|g
  · exact (w.not_gt (endpoint_collision r s (fun i hi => f i (by omega)) g
      (p _ l) (q _ l) (e _ l))).elim
  · exact g
  exact (w.not_gt (endpoint_collision s r (fun i hi => (f i (by omega)).symm) g
    (q _ l) (p _ l) (e _ l).symm)).elim

end ConjectureLab.Collatz.Returns
