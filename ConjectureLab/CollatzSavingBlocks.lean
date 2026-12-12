module

public import ConjectureLab.CollatzInverseSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact number of low bits for a saving test

With d odd inputs and a requested saving of k steps, W_d+k bits
suffice. A target with maximal cost shows that every bit of the
period length is needed, even on positive starts alone.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m x y d t k j s q : ℕ}

/-- Not enough odd inputs yet to prevent divisibility. -/
theorem divisible (le : oddSteps s n ≤ d) : 2^s ∣ orbit grow d n := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,grow_add,restore,grow_scale]
  exact dvd_mul_right _ _

theorem Read.low (r : Read d n t x) (pn : 0 < n) (l : s ≤ t) :
    oddSteps s n ≤ d := by
  have c := (path_to_odd pn r.1 r.2).2
  obtain ⟨j,h⟩ := Nat.exists_eq_add_of_le l
  rw [h,oddSteps_add] at c
  omega

theorem Read.add (r : Read d n t x) (pn : 0 < n) (q : ℕ) :
    orbit grow d (2^t*q+n) = 2^t*(3^d*q+x) := by
  have p := path_to_odd pn r.1 r.2
  have b : Path t d (2^t*q+n) (3^d*q+x) := by
    rw [Path,oddSteps_affine,orbit_shortcut_affine,p.1,p.2]
    exact ⟨rfl,rfl⟩
  exact image_of_path b

theorem Read.even_lift (r : Read d n t x) (pn : 0 < n) (hd : 0 < d)
    (ev : 2 ∣ q) : Can d k (2^t*q+n) ↔ Can d k n := by
  have r' : Read d (2^t*q+n) t (3^d*q+x) := by
    refine ⟨r.add pn q,?_⟩
    have := dvd_mul_of_dvd_right ev (3^d)
    have := r.2
    omega
  have p : 0 < 2^t*q+n := by omega
  have e : 3^d*q+x ≡ x [MOD 3^d] := Nat.mul_add_mod _ _ _
  rw [r'.can_iff p hd,r.can_iff pn hd,cost_congr (r'.unit p hd) (r.unit pn hd) e]

/-- The zero residue, including the input zero, always passes. -/
theorem all_zero (d k : ℕ) : Can d k 0 := ⟨0,by rw [zero_image,mul_zero]⟩

theorem add_block (hd : 0 < d) (n q k : ℕ) :
    Can d k (2^(worst d+k)*q+n) ↔ Can d k n := by
  let s := worst d+k
  rcases Nat.eq_zero_or_pos n with rfl | pn
  · have a : Can d k (2^s*q+0) := by
      rw [add_zero]
      exact ((can_zero d q).scale s).down (by unfold s; omega)
    exact iff_of_true a (all_zero _ _)
  obtain ⟨t,x,r⟩ := read_exists pn d
  rcases le_or_gt s t with l | l
  · have hi : 0 < 2^s*q+n := by omega
    exact iff_of_true (enough hi hd (divisible (by
      rw [oddSteps_affine]
      exact r.low pn l))) (enough pn hd (r.div_iff.mpr l))
  · have ev : 2 ∣ 2^(s-t)*q := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have a := r.even_lift (k := k) pn hd ev
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l.le] at a
    exact a

theorem low_bits (hd : 0 < d) (n k : ℕ) :
    Can d k n ↔ Can d k (n % 2^(worst d+k)) := by
  have a := add_block hd (n % 2^(worst d+k)) (n / 2^(worst d+k)) k
  rwa [Nat.div_add_mod] at a

theorem worst_root (hd : 0 < d) :
    ∃ x : ℕ, ¬3 ∣ x ∧ ¬2 ∣ x ∧ cost d x = worst d := by
  have p := hd.trans_le (worst_bounds d).1
  have ex : ∃ y : ℕ, ¬3 ∣ y ∧ cost d y = worst d := by
    by_contra! bad
    have c : CoverAll d (worst d-1) := by
      intro y u
      obtain ⟨z,a⟩ := cost_spec d u
      have lo := cost_bound d u
      have ne := bad y u
      have b := a.pad (worst d-1-cost d y)
      rw [Nat.sub_add_cancel (by omega : cost d y ≤ worst d-1)] at b
      exact ⟨_,b⟩
    have := worst_le.mpr c
    omega
  obtain ⟨y,u,eq⟩ := ex
  by_cases odd : 2 ∣ y
  · have v : ¬3 ∣ 3^d*1+y := by
      have := dvd_mul_of_dvd_left (dvd_pow_self 3 hd.ne') 1
      omega
    have t : ¬2 ∣ 3^d*1+y := by
      have a : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
      omega
    exact ⟨_,v,t,(cost_congr v u (Nat.mul_add_mod _ _ _)).trans eq⟩
  · exact ⟨y,u,odd,eq⟩

/-- At the last bit there are two positive inputs with opposite answers. -/
theorem switch (hd : 0 < d) (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ¬Can d (k+1) n ∧ Can d (k+1) (2^(worst d+k)+n) := by
  obtain ⟨x,u,odd,eq⟩ := worst_root hd
  obtain ⟨y,p⟩ := cost_spec d u
  rw [eq] at p
  have py : 0 < y := by
    by_contra! le
    have h := image_of_path p
    rw [show y = 0 by omega,zero_image] at h
    have px : 0 < x := by omega
    exact (Nat.mul_pos (Nat.two_pow_pos _) px).ne h
  let n := 2^k*y
  have pn : 0 < n := Nat.mul_pos (Nat.two_pow_pos _) py
  have r : Read d n (worst d+k) x := by
    refine ⟨?_,odd⟩
    unfold n
    rw [grow_scale,image_of_path p,add_comm,pow_add,mul_assoc]
  refine ⟨n,pn,by rw [r.can_iff pn hd,eq]; omega,enough (Nat.add_pos_right _ pn) hd ?_⟩
  have a := r.add pn 1
  rw [mul_one] at a
  rw [a,← add_assoc,pow_succ]
  have od : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
  exact Nat.mul_dvd_mul_left _ (by omega)

def Periodic (d k p : ℕ) := ∀ n : ℕ, 0 < n → (Can d k (p+n) ↔ Can d k n)

theorem Periodic.multiple {p : ℕ} (per : Periodic d k p) (q : ℕ) :
    Periodic d k (q*p) := by
  intro n pn
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,add_comm (q*p),add_assoc]
    exact (per _ (Nat.add_pos_right _ pn)).trans ih

/-- The periods on positive starts are exactly the multiples of
the length of the binary block. -/
theorem period_iff (hd : 0 < d) (hk : 0 < k) (p : ℕ) :
    Periodic d k p ↔ 2^(worst d+k) ∣ p := by
  constructor
  · intro per
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact dvd_zero _
    obtain ⟨a,u,od,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hp.ne' 2 (by decide)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_contra bad
    have le : a ≤ worst d+k := by
      by_contra! lt
      exact bad (eq.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _)
    obtain ⟨n,pn,lo,hi⟩ := switch hd k
    have step := per.multiple (2^(worst d+k-a)) n pn
    have h : u = 2*(u/2)+1 := by omega
    have m : 2^(worst d+k-a)*p+n =
        2^(worst d+(k+1))*(u/2)+(2^(worst d+k)+n) := by
      rw [eq,← mul_assoc,← pow_add,Nat.sub_add_cancel le,← add_assoc (worst d),pow_succ]
      conv_lhs => rw [h]
      ring
    rw [m,add_block hd] at step
    exact lo (step.mp hi)
  · rintro ⟨q,rfl⟩ n _
    exact add_block hd n q k

end
end Savings
end ConjectureLab.Collatz
