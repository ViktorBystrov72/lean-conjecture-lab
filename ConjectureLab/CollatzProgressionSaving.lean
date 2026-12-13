module

public import ConjectureLab.CollatzProgressionTest
public import ConjectureLab.CollatzSavingBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A congruence-preserving saving at fixed depth

The target is read at its odd part. For a fixed class of
witnesses the exact inverse time matters, since padding a path
by initial halvings may change the class.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M t d k b n m p x y v h : ℕ}

/-- Minimal common time at this depth, when it exists. -/
def Sharp (M d t : ℕ) := Routes M d t ∧ ¬Routes M d (t-1)

theorem Sharp.positive (q : Sharp M d t) : 0<t := by
  by_contra! h
  exact q.2 (by rw [show t-1=t by omega]; exact q.1)

theorem Sharp.exists (g : Routes M d t) (hd : 0<d) :
    ∃ s ≤ t, Sharp M d s := by
  classical
  let f : ∃ s, Routes M d s := ⟨t,g⟩
  have q := Nat.find_spec f
  have p := hd.trans_le ((worst_bounds _).1.trans q.bound)
  exact ⟨_,Nat.find_min' f g,q,Nat.find_min f (by omega)⟩

theorem sharp_eventually (pm : 0<M) (dep : depth M ≤ d) :
    ∃ t ≤ allowance M+worst d, Sharp M d t :=
  Sharp.exists (clock pm dep le_rfl) (by unfold depth at dep; omega)

theorem read_iff (r : Read d n t x) (pn : 0<n) :
    ToClass M b d k n ↔ k ≤ t ∧ ∃ y, Path (t-k) d y x ∧ y ≡ b [MOD M] := by
  constructor
  · rintro ⟨y,u,e⟩
    have l : k ≤ t := r.div_iff.mp ⟨orbit grow d y,e⟩
    have f : orbit grow d y = 2^(t-k)*x := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
      rw [← e,← mul_assoc,← pow_add,Nat.add_sub_of_le l,r.1]
    exact ⟨l,_,path_to_odd (source_pos pn e) f r.2,u⟩
  rintro ⟨l,y,p,u⟩
  exact ⟨y,u,by rw [image_of_path p,← mul_assoc,← pow_add,Nat.add_sub_of_le l,r.1]⟩

theorem Routes.enough (q : Routes M d h) (pn : 0<n) (hd : 0<d)
    (dv : 2^(h+k) ∣ orbit grow d n) (b : ℕ) : ToClass M b d k n := by
  obtain ⟨t,x,r⟩ := read_exists pn d
  have e := r.div_iff.mp dv
  exact (read_iff r pn).mpr ⟨by omega,(q.later (by omega : h ≤ t-k)) x (r.unit pn hd) b⟩

theorem transport (e : v ≡ x [MOD M*3^d]) :
    (∃ y, Path t d y v ∧ y ≡ b [MOD M]) ↔
      ∃ y, Path t d y x ∧ y ≡ b [MOD M] := by
  rw [exact_path,exact_path]
  exact ⟨fun ⟨w,p,f⟩ => ⟨w,p,f.trans (e.mul_left _)⟩,
    fun ⟨w,p,f⟩ => ⟨w,p,f.trans (e.symm.mul_left _)⟩⟩

theorem read_add (r : Read d n t x) (pn : 0<n)
    (ev : 2 ∣ p) (l : M ∣ p) :
    ToClass M b d k (2^t*p+n) ↔ ToClass M b d k n := by
  have r' : Read d (2^t*p+n) t (3^d*p+x) := by
    refine ⟨r.add pn p,?_⟩
    have := dvd_mul_of_dvd_right ev (3^d)
    have := r.2
    omega
  have e : 3^d*p+x ≡ x [MOD M*3^d] := by
    have u : M*3^d ∣ 3^d*p := by rw [mul_comm M]; exact mul_dvd_mul_left _ l
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr u).add_right x
  rw [read_iff r' (by omega),read_iff r pn,transport e]

theorem Routes.block (g : Routes M d h) (pn : 0<n) (hd : 0<d) (p k b : ℕ) :
    ToClass M b d k (M*(2^(h+k)*p)+n) ↔ ToClass M b d k n := by
  rw [mul_left_comm M]
  obtain ⟨t,x,r⟩ := read_exists pn d
  rcases le_or_gt (h+k) t with l|l
  · exact iff_of_true (g.enough (by omega) hd (divisible (by
      rw [oddSteps_affine]
      exact r.low pn l)) b) (g.enough pn hd (r.div_iff.mpr l) b)
  · have ev : 2 ∣ 2^(h+k-t)*(M*p) := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have a := read_add (M := M) (b := b) (k := k) r pn ev
      (dvd_mul_of_dvd_right (dvd_mul_right M p) _)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l.le] at a
    exact a

end
end Progressions
end ConjectureLab.Collatz
