module

public import ConjectureLab.CollatzSparseHeightIntervals
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The external interval premise in multiplicative form

The externally supplied result is the rational special case of
J.-H. Evertse and R. G. Ferretti, A further improvement of the
Quantitative Subspace Theorem, Annals of Mathematics 177 (2013),
513–590, Theorem 1.2 with (1.3), (1.5)–(1.7) and Lemma 15.3.

We choose coordinate forms at infinity and 3, and replace the row o
by the sum of the coordinates at 2. The reciprocal of the exponent
in that theorem is denoted by b. Only one nonempty zero subsum
vanishing throughout the exceptional space is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset Real

noncomputable section

attribute [local instance] primeFact

variable {n R : ℕ} {w : Triple n} {o : Fin n} {z : Fin n → ℤ}

def largest (o : Fin n) (f : Fin n → ℝ) : ℝ := univ.sup' ⟨o,mem_univ _⟩ f

theorem attains (o : Fin n) (f : Fin n → ℝ) : ∃ i, largest o f = f i := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' (s:=univ) ⟨o,mem_univ _⟩ f
  exact ⟨i,eq⟩

def Normalized (o : Fin n) (w : Triple n) : Prop :=
  (∑ i, w.arch i) = 0 ∧ (∑ i, w.threeAdic i) = 0 ∧ (∑ i, w.twoAdic i) = 0 ∧
    largest o w.arch + largest o w.threeAdic + largest o w.twoAdic ≤ 1

theorem Admissible.normalized (ok : Admissible w) (o : Fin n) : Normalized o w := by
  obtain ⟨i,hi⟩ := attains o w.arch
  obtain ⟨j,hj⟩ := attains o w.threeAdic
  obtain ⟨k,hk⟩ := attains o w.twoAdic
  exact ⟨ok.1,ok.2.1,ok.2.2.1,by rw [hi,hj,hk]; exact ok.2.2.2 i j k⟩

def rowQ (o : Fin n) (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  if i=o then ∑ j, v j else v i

def outside (o : Fin n) (v : Fin n → ℚ) : ℝ :=
  ∏' p : Nat.Primes, if p ∈ places then (1:ℝ)
    else largest o (fun i => ‖(v i : PadicAlgCl p.val)‖)

/-- The product of local maxima, including all unselected places. -/
def twisted (o : Fin n) (w : Triple n) (Q : ℝ) (v : Fin n → ℚ) : ℝ :=
  largest o (fun i => |(v i:ℝ)| * Q^(-w.arch i)) *
  largest o (fun i => ‖(v i : PadicAlgCl three.val)‖ * Q^(-w.threeAdic i)) *
  largest o (fun i => ‖(rowQ o v i : PadicAlgCl two.val)‖ * Q^(-w.twoAdic i)) *
  outside o v

/-- Published interval conclusion for the specified forms over the
rationals. An upper bound on the interval count suffices. -/
def EvertseFerretti : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (o : Fin n) (w : Triple n), Normalized o w →
  ∀ b : ℝ, 1 ≤ b →
    ∃ T : Submodule ℚ (Fin n → ℚ),
      (∃ I : Finset (Fin n), I.Nonempty ∧ ∀ v ∈ T, ∑ i ∈ I, v i = 0) ∧
      ∃ M : ℕ, (M:ℝ) ≤ 10^5 * 4^n * (n:ℝ)^10 * b^2 * log (6*n*b) ∧
      ∃ q : Fin M → ℝ, (∀ i, (n:ℝ)^b ≤ q i) ∧
      ∀ Q : ℝ, 1 ≤ Q →
        (∃ v : Fin n → ℚ, v ∉ T ∧ twisted o w Q v ≤ Q^(-(1/b))) →
        Q < (n:ℝ)^b ∨ ∃ i, q i ≤ Q ∧ Q < q i ^ (b * log (6*n))

def rational (z : Fin n → ℤ) (i : Fin n) : ℚ := z i

theorem row_cast (o : Fin n) (z : Fin n → ℤ) (i : Fin n) :
    rowQ o (rational z) i = (row o z i:ℚ) := by
  unfold rowQ row rational
  split <;> simp

theorem outside_le_one (o : Fin n) (z : Fin n → ℤ) :
    outside o (rational z) ≤ 1 := by
  apply tprod_le_of_prod_le' le_rfl
  intro s
  apply prod_le_one₀
  · intro p _
    split
    · exact zero_le_one
    obtain ⟨i,eq⟩ := attains o (fun j => ‖(rational z j : PadicAlgCl p.val)‖)
    rw [eq]
    exact norm_nonneg _
  intro p _
  split
  · exact le_rfl
  obtain ⟨i,eq⟩ := attains o (fun j => ‖(rational z j : PadicAlgCl p.val)‖)
  rw [eq,rational,Rat.cast_intCast]
  exact local_int p _

theorem Nondegenerate.outside_space (nz : Nondegenerate z)
    {T : Submodule ℚ (Fin n → ℚ)}
    (ht : ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ v ∈ T, ∑ i ∈ I, v i = 0) :
    rational z ∉ T := by
  obtain ⟨I,ne,zero⟩ := ht
  intro mem
  have a := zero _ mem
  unfold rational at a
  exact nz I ne (by exact_mod_cast a)

theorem Small.product (f : Small o w R z) (nz : Nondegenerate z)
    (i j k : Fin n) :
    (|(z i:ℝ)| * (parameter R)^(-w.arch i)) *
      (‖(z j : PadicAlgCl three.val)‖ * (parameter R)^(-w.threeAdic j)) *
      (‖(row o z k : PadicAlgCl two.val)‖ * (parameter R)^(-w.twoAdic k)) ≤
        (parameter R)^(-(1/(8192*(n:ℝ)))) := by
  have pi : 0 < |(z i:ℝ)| := abs_pos.mpr (by exact_mod_cast nz.coord i)
  have pj : 0 < ‖(z j : PadicAlgCl three.val)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast nz.coord j)
  have pk : 0 < ‖(row o z k : PadicAlgCl two.val)‖ :=
    norm_pos_iff.mpr (by exact_mod_cast nz.row_ne o k)
  have pq : 0 < parameter R := by unfold parameter; positivity
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul pi.ne' (by positivity),log_mul pj.ne' (by positivity),log_mul pk.ne' (by positivity),
    log_rpow pq,log_rpow pq,log_rpow pq,log_rpow pq]
  have q : log (parameter R) = 8 * R * log 2 := by
    rw [parameter,log_pow]
    push_cast
    rfl
  rw [q,show (1:ℝ)/(8192*(n:ℝ)) = (1/8192)/(n:ℝ) by ring]
  linarith only [f i j k]

theorem Small.twisted_bound (f : Small o w R z) (nz : Nondegenerate z) :
    twisted o w (parameter R) (rational z) ≤ (parameter R)^(-(1/(8192*(n:ℝ)))) := by
  unfold twisted
  obtain ⟨i,hi⟩ := attains o
    (fun i => |(rational z i:ℝ)| * (parameter R)^(-w.arch i))
  obtain ⟨j,hj⟩ := attains o
    (fun i => ‖(rational z i : PadicAlgCl three.val)‖ * (parameter R)^(-w.threeAdic i))
  obtain ⟨k,hk⟩ := attains o
    (fun i => ‖(rowQ o (rational z) i : PadicAlgCl two.val)‖ * (parameter R)^(-w.twoAdic i))
  rw [hi,hj,hk,row_cast]
  simp only [rational,Rat.cast_intCast]
  have pq : 0 < parameter R := by unfold parameter; positivity
  exact (mul_le_of_le_one_right (by positivity) (outside_le_one o z)).trans
    (f.product nz i j k)

theorem EvertseFerretti.intervals (source : EvertseFerretti) : Intervals := by
  intro n hn o w ok
  let b := 8192*(n:ℝ)
  have nn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pb : 1 ≤ b := by unfold b; linarith only [nn]
  obtain ⟨T,ht,M,mm,q,qq,cover⟩ := source n hn o w (ok.normalized o) b pb
  have eq : (n:ℝ)^b = (n:ℝ)^(8192*n) := by
    rw [show b=((8192*n:ℕ):ℝ) by unfold b; push_cast; rfl,rpow_natCast]
  refine ⟨M,mm,q,fun i => (one_le_rpow nn (zero_le_one.trans pb)).trans (qq i),?_⟩
  intro R _ z nz small
  have one : 1 ≤ parameter R := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hit := cover (parameter R) one
    ⟨rational z,nz.outside_space ht,small.twisted_bound nz⟩
  rw [eq] at hit
  exact hit

end
end ConjectureLab.Collatz.Sparse.HeightGrid
