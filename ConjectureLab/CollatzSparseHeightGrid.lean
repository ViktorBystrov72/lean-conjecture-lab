module

public import ConjectureLab.CollatzSparseNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The three local inequalities for the height-increment argument

The interval input is the integer specialization of the theorem of
Evertse and Ferretti with its initial interval and further intervals
already counted on dyadic scales. The parameter Q is 2^(8R), and the
exponent in the conclusion of the interval theorem is 1/(8192n).

All places use coordinates except for one row at 2 which uses their
sum. We retain integral coordinates throughout. The common multiple
of log 3 in the archimedean and 3-adic bounds cancels exactly.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset Real

noncomputable section

attribute [local instance] primeFact

variable {n R : ℕ}

def gamma : ℝ := log 3 / log 2

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem gamma_log : gamma * log 2 = log 3 := div_mul_cancel₀ _ log_two_pos.ne'

theorem gamma_range : 1 ≤ gamma ∧ gamma ≤ 2 := by
  have a := log_le_log (by positivity) (show (2:ℝ) ≤ 3 by norm_num)
  have b := log_le_log (by positivity) (show (3:ℝ) ≤ 2^2 by norm_num)
  rw [log_pow] at b
  norm_num at b
  exact ⟨(one_le_div log_two_pos).mpr a,(div_le_iff₀ log_two_pos).mpr b⟩

/-- Index the replaced row by an arbitrary element of Fin n. -/
def row (o : Fin n) (z : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i=o then ∑ j, z j else z i

def Nondegenerate (z : Fin n → ℤ) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → ∑ i ∈ J, z i ≠ 0

theorem Nondegenerate.coord {z : Fin n → ℤ} (nz : Nondegenerate z) (i : Fin n) :
    z i ≠ 0 := by
  simpa only [sum_singleton] using nz {i} (singleton_nonempty i)

theorem Nondegenerate.row_ne {z : Fin n → ℤ} (nz : Nondegenerate z) (o i : Fin n) :
    row o z i ≠ 0 := by
  unfold row
  split
  · exact nz univ ⟨o,mem_univ _⟩
  exact nz.coord _

theorem log_local (p : Nat.Primes) (z : ℤ) (r : ℕ)
    (nz : z ≠ 0) (dv : (p.val:ℤ)^r ∣ z) :
    log ‖(z : PadicAlgCl p.val)‖ ≤ -(r:ℝ) * log (p.val:ℝ) := by
  have cap : ‖(z : PadicAlgCl p.val)‖ ≤ ((p.val:ℝ)^r)⁻¹ := by
    obtain ⟨a,rfl⟩ := dv
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,norm_mul,norm_pow,
      show ‖(p.val : PadicAlgCl p.val)‖ = (p.val:ℝ)⁻¹ from local_self p,inv_pow]
    exact mul_le_of_le_one_right (by positivity) (local_int p a)
  have h := log_le_log (norm_pos_iff.mpr (by exact_mod_cast nz)) cap
  rwa [log_inv,log_pow,← neg_mul] at h

theorem log_arch (c : ℤ) (a b : ℕ) (nz : c ≠ 0) :
    log |((c*2^a*3^b:ℤ):ℝ)| =
      log |(c:ℝ)| + (a:ℝ)*log 2 + (b:ℝ)*log 3 := by
  have pc : 0 < |(c:ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,abs_mul,
    abs_of_pos (show (0:ℝ) < 2^a by positivity),abs_of_pos (show (0:ℝ) < 3^b by positivity)]
  rw [log_mul (by positivity) (by positivity),log_mul pc.ne' (by positivity),log_pow,log_pow]

structure Triple (n : ℕ) where
  arch : Fin n → ℝ
  threeAdic : Fin n → ℝ
  twoAdic : Fin n → ℝ

def mean (a : Fin n → ℝ) : ℝ := (∑ i, a i) / n

def center (a : Fin n → ℝ) (i : Fin n) : ℝ := (a i - mean a) / 8

def Triple.weights (a : Triple n) : Triple n :=
  ⟨center a.arch,center a.threeAdic,center a.twoAdic⟩

def Admissible (w : Triple n) : Prop :=
  (∑ i, w.arch i) = 0 ∧ (∑ i, w.threeAdic i) = 0 ∧
  (∑ i, w.twoAdic i) = 0 ∧
  ∀ i j k, w.arch i + w.threeAdic j + w.twoAdic k ≤ 1

/-- Logarithmic twisted-height inequality on the three selected places.
All triples of rows are used, so each maximum includes the twist.
The remaining finite places contribute at most one on integers. -/
def Small (o : Fin n) (w : Triple n) (R : ℕ) (z : Fin n → ℤ) : Prop :=
  ∀ i j k, log |(z i:ℝ)| + log ‖(z j : PadicAlgCl three.val)‖ +
    log ‖(row o z k : PadicAlgCl two.val)‖ ≤
    8 * R * log 2 * (w.arch i + w.threeAdic j + w.twoAdic k - (1/8192)/(n:ℝ))

/-- The dyadic consequence of the published interval theorem. It is an
explicit external input, with no location bound on the finite set. -/
def IntervalInput : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (o : Fin n) (w : Triple n), Admissible w →
    ∃ E : Finset ℕ, E.card ≤ 2^76 * 4^n * n^16 ∧
      ∀ (R : ℕ), 0 < R → ∀ z : Fin n → ℤ, Nondegenerate z →
        Small o w R z → Nat.log 2 R ∈ E

theorem mean_mul (hn : 0 < n) (a : Fin n → ℝ) : (n:ℝ) * mean a = ∑ i, a i := by
  unfold mean
  exact mul_div_cancel₀ _ (by positivity)

theorem center_sum (hn : 0 < n) (a : Fin n → ℝ) : (∑ i, center a i) = 0 := by
  simp only [center,div_eq_mul_inv,← sum_mul,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mean_mul hn,sub_self,zero_mul]

theorem center_bound (hn : 0 < n) (a : Fin n → ℝ) (i : Fin n) (d : ℝ)
    (width : ∀ j, a i - a j ≤ d) : center a i ≤ d/8 := by
  have h : (∑ j, (a i - a j)) ≤ ∑ _j : Fin n, d :=
    sum_le_sum (fun j _ => width j)
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [← mean_mul hn a,← mul_sub] at h
  exact div_le_div_of_nonneg_right ((mul_le_mul_iff_right₀
    (by positivity : (0:ℝ)<n)).mp h) (by norm_num)

theorem Triple.admissible (a : Triple n) (hn : 0 < n)
    (ha : ∀ i j, a.arch i - a.arch j ≤ 3)
    (h3 : ∀ i j, a.threeAdic i - a.threeAdic j ≤ 2)
    (h2 : ∀ i j, a.twoAdic i - a.twoAdic j ≤ 1) : Admissible a.weights := by
  refine ⟨center_sum hn _,center_sum hn _,center_sum hn _,?_⟩
  intro i j k
  change center a.arch i + center a.threeAdic j + center a.twoAdic k ≤ 1
  linarith only [center_bound hn _ i _ (ha i),center_bound hn _ j _ (h3 j),
    center_bound hn _ k _ (h2 k)]

theorem Triple.small (a : Triple n) (o : Fin n) (z : Fin n → ℤ) (offset : ℝ)
    (total : mean a.arch + mean a.threeAdic + mean a.twoAdic ≤ -(1/1024)/(n:ℝ))
    (ha : ∀ i, log |(z i:ℝ)| ≤ R * log 2 * a.arch i + offset)
    (h3 : ∀ i, log ‖(z i:PadicAlgCl three.val)‖ ≤ R * log 2 * a.threeAdic i - offset)
    (h2 : ∀ i, log ‖(row o z i:PadicAlgCl two.val)‖ ≤ R * log 2 * a.twoAdic i) :
    Small o a.weights R z := by
  intro i j k
  have s := mul_le_mul_of_nonneg_left total
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) log_two_pos.le)
  let b := a.arch i + a.threeAdic j + a.twoAdic k
  let q := mean a.arch + mean a.threeAdic + mean a.twoAdic
  calc
    _ ≤ R * log 2 * b := by unfold b; linarith only [ha i,h3 j,h2 k]
    _ = R * log 2 * q + R * log 2 * (b-q) := by ring
    _ ≤ R * log 2 * (-(1/1024)/(n:ℝ)) + R * log 2 * (b-q) := add_le_add_left s _
    _ = _ := by simp only [weights,center,b,q]; ring

/-- The two rounded, normalized lists of counts and the height allowances
used at the initial term and in the divisibility estimate. -/
structure Grid (n : ℕ) where
  first : Fin n
  A : Fin n → ℝ
  B : Fin n → ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Grid

variable (G : Grid n)

def flags (i : Fin n) := if i=G.first then G.c else 0

def levels : Triple n :=
  ⟨fun i => G.A i - (gamma-1)*G.B i + (G.a + 1/2048)/n + G.flags i,
   fun i => gamma * (G.B i + G.b/n),
   fun i => if i=G.first then -G.d else -G.A i-G.B i⟩

structure Valid : Prop where
  dim : 2 ≤ n
  headA : G.A G.first = 0
  headB : G.B G.first = 0
  nA : ∀ i, 0 ≤ G.A i
  nB : ∀ i, 0 ≤ G.B i
  sums : ∀ i, G.A i + G.B i ≤ 1
  cost : 0 ≤ G.c ∧ G.c ≤ 1
  saved : 0 ≤ G.d ∧ G.d ≤ 1
  balance : G.a + gamma * G.b + 1/2048 + G.c - G.d ≤ -(1/1024)

theorem levels_sum (ok : G.Valid) :
    mean G.levels.arch + mean G.levels.threeAdic + mean G.levels.twoAdic ≤
      -(1/1024)/(n:ℝ) := by
  have hn : (n:ℝ) ≠ 0 := by
    have h := ok.dim
    exact_mod_cast (show n ≠ 0 by omega)
  have eq (i : Fin n) :
      G.levels.arch i + G.levels.threeAdic i + G.levels.twoAdic i =
      (G.a + gamma*G.b + 1/2048) / (n:ℝ) +
        (if i=G.first then G.c-G.d else 0) := by
    by_cases e : i=G.first
    · simp only [levels,flags,e,ite_true,ok.headA,ok.headB]
      ring
    simp only [levels,flags,ite_eq_right e]
    ring
  unfold mean
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  simp only [eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hn,sum_ite_eq',mem_univ,ite_true]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith only [ok.balance]

theorem levels_admissible (ok : G.Valid) : Admissible G.levels.weights := by
  have nd : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) ok.dim
  obtain ⟨g1,g2⟩ := gamma_range
  have bd (i : Fin n) : 0 ≤ G.flags i ∧ G.flags i ≤ 1 := by
    unfold flags
    split
    · exact ok.cost
    norm_num
  have t (i : Fin n) : -1 ≤ G.levels.twoAdic i ∧ G.levels.twoAdic i ≤ 0 := by
    simp only [levels]
    split
    · constructor <;> linarith only [ok.saved.1,ok.saved.2]
    constructor <;> linarith only [ok.sums i,ok.nA i,ok.nB i]
  apply G.levels.admissible nd
  · intro i j
    simp only [levels]
    linarith only [ok.nA i,ok.nA j,ok.nB i,ok.nB j,ok.sums i,ok.sums j,
      (bd i).2,(bd j).1,mul_le_mul_of_nonneg_right g1 (ok.nB i),
      mul_le_mul_of_nonneg_right g2 (ok.nB j)]
  · intro i j
    simp only [levels]
    linarith only [ok.nA i,ok.nB i,ok.nB j,ok.sums i,
      mul_le_mul_of_nonneg_right g2 (ok.nB i),mul_le_mul_of_nonneg_right g1 (ok.nB j)]
  intro i j
  linarith only [(t i).2,(t j).1]

end Grid

namespace Grid

variable {G : Grid n} {z : Fin n → ℤ}

/-- Positions and cumulative counts satisfy the indicated grid inequalities.
The final surviving integer list has no vanishing subsum. -/
structure Representation (G : Grid n) (R : ℕ) (z : Fin n → ℤ) where
  U : ℕ
  p : Fin n → ℕ
  u : Fin n → ℕ
  C : Fin n → ℤ
  power : ℕ
  nondeg : Nondegenerate z
  coord : ∀ i, z i = C i * 2^(p i) * 3^(u i)
  divides : (2:ℤ)^power ∣ ∑ i, z i
  full : G.d * R ≤ (power : ℝ)
  size : ∀ i, log |(C i:ℝ)| ≤ R * log 2 * ((1/2048)/(n:ℝ) + G.flags i)
  lowerA : ∀ i, R * G.A i ≤ (p i:ℝ) - U + u i
  upperA : ∀ i, (p i:ℝ) - U + u i ≤ R * (G.A i + G.a/n)
  lowerB : ∀ i, R * G.B i ≤ (U:ℝ) - u i
  upperB : ∀ i, (U:ℝ) - u i ≤ R * (G.B i + G.b/n)

namespace Representation

variable (w : G.Representation R z)

include w in
theorem arch_bound (i : Fin n) :
    log |(z i:ℝ)| ≤ R * log 2 * G.levels.arch i + w.U * log 3 := by
  have nz : w.C i ≠ 0 := by
    intro h
    exact w.nondeg.coord i (by rw [w.coord i,h,zero_mul,zero_mul])
  have a := mul_le_mul_of_nonneg_right (w.upperA i) log_two_pos.le
  have b := mul_le_mul_of_nonneg_right (w.lowerB i)
    (mul_nonneg (sub_nonneg.mpr gamma_range.1) log_two_pos.le)
  rw [w.coord i,log_arch _ _ _ nz,← gamma_log]
  simp only [levels,add_div]
  linarith only [w.size i,a,b]

theorem three_bound (i : Fin n) :
    log ‖(z i : PadicAlgCl three.val)‖ ≤
      R * log 2 * G.levels.threeAdic i - w.U * log 3 := by
  have d : (three.val:ℤ)^(w.u i) ∣ z i := by
    rw [w.coord i]
    change (3:ℤ)^(w.u i) ∣ _
    exact dvd_mul_left _ _
  have h := log_local three (z i) _ (w.nondeg.coord i) d
  rw [show (three.val:ℝ) = 3 by norm_num [three]] at h
  have a := mul_le_mul_of_nonneg_right (w.upperB i) (log_pos (by norm_num : (1:ℝ) < 3)).le
  rw [← gamma_log] at h a ⊢
  simp only [levels]
  linarith only [h,a]

include w in
theorem two_bound (i : Fin n) :
    log ‖(row G.first z i : PadicAlgCl two.val)‖ ≤ R * log 2 * G.levels.twoAdic i := by
  by_cases e : i=G.first
  · have d : (two.val:ℤ)^w.power ∣ row G.first z i := by
      simp only [row,e,ite_true]
      exact w.divides
    have a := log_local two _ _ (w.nondeg.row_ne G.first i) d
    rw [show (two.val:ℝ) = 2 by norm_num [two]] at a
    simp only [levels,ite_eq_left e]
    linarith only [a,mul_le_mul_of_nonneg_right w.full log_two_pos.le]
  have d : (two.val:ℤ)^(w.p i) ∣ row G.first z i := by
    simp only [row,ite_eq_right e,w.coord i]
    change (2:ℤ)^(w.p i) ∣ _
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have a := log_local two _ _ (w.nondeg.row_ne G.first i) d
  rw [show (two.val:ℝ) = 2 by norm_num [two]] at a
  simp only [levels,ite_eq_right e]
  have b := mul_le_mul_of_nonneg_right (w.lowerA i) log_two_pos.le
  have c := mul_le_mul_of_nonneg_right (w.lowerB i) log_two_pos.le
  linarith only [a,b,c]

include w in
theorem small (ok : G.Valid) : Small G.first G.levels.weights R z :=
  G.levels.small G.first z (w.U * log 3) (G.levels_sum ok)
    w.arch_bound w.three_bound w.two_bound

end Representation

/-- One finite set works for all admissible lengths and integer lists
represented on a fixed grid, including variable coefficients. -/
theorem exceptional (input : IntervalInput) (ok : G.Valid) :
    ∃ E : Finset ℕ, E.card ≤ 2^76 * 4^n * n^16 ∧
      ∀ (R : ℕ), 0 < R → ∀ z : Fin n → ℤ, G.Representation R z → Nat.log 2 R ∈ E := by
  obtain ⟨E,card,hit⟩ := input n ok.dim G.first G.levels.weights (G.levels_admissible ok)
  exact ⟨E,card,fun R pos z w => hit R pos z w.nondeg (w.small ok)⟩

end Grid

end
end ConjectureLab.Collatz.Sparse.HeightGrid
