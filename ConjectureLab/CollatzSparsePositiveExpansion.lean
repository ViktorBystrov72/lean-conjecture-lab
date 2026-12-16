module

public import ConjectureLab.CollatzSparsePositivePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A positive coordinate for each pair of runs

The even count at the previous boundary occurs in the lower bound
for divisibility. The current count occurs in the upper bound for
the archimedean size. The sum keeps the previous even count at its
final boundary. All statements are over natural numbers here.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Finset

noncomputable section

variable {a b d n x y t i j : ℕ}

def coeff (x : ℕ) (E : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then x+1 else 2^(E i) - 2^(E (i-1))

def value (x o : ℕ) (E O : ℕ → ℕ) (i : ℕ) : ℕ :=
  coeff x E i * 2^(O i) * 3^(o-O i)

structure Table (n d x t : ℕ) where
  pos : 0 < n
  E : ℕ → ℕ
  O : ℕ → ℕ
  e0 : E 0 = 0
  o0 : O 0 = 0
  strict : ∀ ⦃i j⦄, i < j → j < n → E i < E j
  mono : ∀ ⦃i j⦄, i ≤ j → j < n → O i ≤ O j
  evens : ∀ i < n, E i ≤ t - oddSteps t x
  odds : ∀ i < n, O i ≤ oddSteps t x
  last : E (n-1) + d + oddSteps t x = t
  total : (∑ i ∈ range n, value x (oddSteps t x) E O i) =
    2^(oddSteps t x+E (n-1)) * (2^d*orbit shortcut t x+1)

namespace Table

theorem single (w : Piece x b a) : Nonempty (Table 1 a x (b+a)) := by
  refine ⟨⟨Nat.zero_lt_one,fun _ => 0,fun _ => 0,rfl,rfl,?_,?_,?_,?_,?_,?_⟩⟩
  · intros; omega
  · intros; exact le_rfl
  · intros; exact Nat.zero_le _
  · intros; exact Nat.zero_le _
  · rw [w.odds]; omega
  simp only [sum_range_one,value,coeff,ite_true,w.odds,Nat.sub_zero,Nat.add_zero,
    pow_zero,mul_one]
  rw [w.formula,mul_comm]

theorem combine (w : Piece y b a) (o v d : ℕ) :
    (2^(o+v)*(2^d*y+1))*3^b + (2^(v+d)-2^v)*2^o*3^b =
      2^(o+b+(v+d)) * (2^a*orbit shortcut (b+a) y+1) := by
  have h : (2^(v+d)-2^v : ℕ)+2^v = 2^(v+d) :=
    Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  calc
    _ = (2^v*2^d*y+(2^(v+d)-2^v+2^v))*2^o*3^b := by
      rw [pow_add 2 o v]
      ring
    _ = 2^(o+(v+d))*(3^b*(y+1)) := by
      rw [h,pow_add 2 o _,pow_add 2 v d]
      ring
    _ = _ := by
      rw [← w.formula,show o+b+(v+d)=o+(v+d)+b by omega,pow_add _ _ b,mul_assoc]

def extend (f : ℕ → ℕ) (n c : ℕ) (i : ℕ) := if i<n then f i else c

theorem add (T : Table n d x t) (pd : 0 < d) (w : Piece (orbit shortcut t x) b a) :
    Nonempty (Table (n+1) a x (t+(b+a))) := by
  let o := oddSteps t x
  let e := T.E (n-1)+d
  let E := extend T.E n e
  let O := extend T.O n o
  have pn := T.pos
  have finish : e+o=t := T.last
  have cnt : oddSteps (t+(b+a)) x = o+b := by rw [oddSteps_add,w.odds]
  have eb (i : ℕ) (hi : i<n) : E i < e := by
    have he : E i ≤ T.E (n-1) := by
      rw [show E i=T.E i from ite_eq_left hi]
      rcases lt_or_eq_of_le (show i ≤ n-1 by omega) with h|h
      · exact (T.strict h (by omega)).le
      rw [h]
    unfold e
    omega
  have ob (i : ℕ) (hi : i<n) : O i ≤ o := by
    rw [show O i=T.O i from ite_eq_left hi]
    exact T.odds _ hi
  have endE : E n = e := ite_eq_right (lt_irrefl _)
  have endO : O n = o := ite_eq_right (lt_irrefl _)
  refine ⟨⟨Nat.succ_pos _,E,O,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (ite_eq_left pn).trans T.e0
  · exact (ite_eq_left pn).trans T.o0
  · intro i j ij hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [show E i = T.E i from ite_eq_left (ij.trans h),show E j=T.E j from ite_eq_left h]
      exact T.strict ij h
    rw [endE]
    exact eb i ij
  · intro i j ij hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · rw [show O i = T.O i from ite_eq_left (ij.trans_lt h),show O j=T.O j from ite_eq_left h]
      exact T.mono ij h
    rw [endO]
    rcases lt_or_eq_of_le ij with h|rfl
    · exact ob i h
    exact endO.le
  · intro i hi
    rw [cnt]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · have := eb i h
      omega
    rw [endE]
    omega
  · intro i hi
    rw [cnt]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact (ob i h).trans (Nat.le_add_right _ _)
    rw [endO]
    omega
  · rw [Nat.add_sub_cancel,endE,cnt]
    omega
  rw [sum_range_succ,Nat.add_sub_cancel,endE,cnt,shortcut_orbit_add]
  have prev : (∑ i ∈ range n, value x (o+b) E O i) =
      (∑ i ∈ range n, value x o T.E T.O i)*3^b := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have hx : T.O i ≤ o := T.odds i h
    have shift : o+b-T.O i=o-T.O i+b := by omega
    rw [value,value,show O i=T.O i from ite_eq_left h,shift,pow_add _ _ b]
    unfold coeff
    rw [show E i=T.E i from ite_eq_left h,show E (i-1)=T.E (i-1) from ite_eq_left (by omega)]
    ring
  have old : (∑ i ∈ range n, value x o T.E T.O i) =
      2^(o+T.E (n-1))*(2^d*orbit shortcut t x+1) := T.total
  rw [prev,old,value,coeff,ite_eq_right pn.ne',endE,endO,
    show E (n-1)=T.E (n-1) from ite_eq_left (by omega),Nat.add_sub_cancel_left]
  exact combine w o (T.E (n-1)) d

end Table

theorem Path.expand (f : Path n d x t) (pn : 0 < n) : Nonempty (Table n d x t) := by
  induction f with
  | nil => exact (lt_irrefl 0 pn).elim
  | @step k g x t b a front link w ih =>
    rcases Nat.eq_zero_or_pos k with rfl|pk
    · cases front
      simpa only [orbit,Nat.zero_add] using Table.single w
    obtain ⟨T⟩ := ih pk
    exact T.add (link pk) w

namespace Table

variable (T : Table n d x t)

def Z (i : Fin n) : ℤ := value x (oddSteps t x) T.E T.O i

theorem coeff_pos (i : Fin n) : 0 < coeff x T.E i := by
  unfold coeff
  split
  · omega
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide)
    (T.strict (by omega) i.isLt))

theorem nondeg : Nondegenerate T.Z := by
  intro J ne
  apply ne_of_gt
  apply sum_pos _ ne
  intro i _
  have := T.coeff_pos i
  unfold Z value
  positivity

theorem sum_Z : (∑ i, T.Z i) =
    ((2^(oddSteps t x + T.E (n-1))*(2^d*orbit shortcut t x+1) : ℕ):ℤ) := by
  unfold Z
  rw [← Nat.cast_sum,Fin.sum_univ_eq_sum_range _ n]
  exact congrArg Nat.cast T.total

theorem sum_two : (2:ℤ)^(oddSteps t x+T.E (n-1)) ∣ ∑ i, T.Z i := by
  rw [T.sum_Z,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact dvd_mul_right _ _

theorem three (i : Fin n) : (3:ℤ)^(oddSteps t x-T.O i) ∣ T.Z i := by
  unfold Z value
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact dvd_mul_left _ _

theorem two (i : Fin n) (nz : i.val≠0) : (2:ℤ)^(T.E (i-1:ℕ)+T.O i) ∣ T.Z i := by
  have lt := T.strict (i:=i.val-1) (by omega) i.isLt
  have a : 2^(T.E (i-1:ℕ)) ∣ coeff x T.E i := by
    rw [coeff,ite_eq_right nz]
    exact Nat.dvd_sub (pow_dvd_pow 2 lt.le) (dvd_refl _)
  have b : 2^(T.E (i-1:ℕ)+T.O i) ∣ value x (oddSteps t x) T.E T.O i := by
    rw [pow_add,value]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right a _) _
  unfold Z
  exact_mod_cast b

end Table

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
