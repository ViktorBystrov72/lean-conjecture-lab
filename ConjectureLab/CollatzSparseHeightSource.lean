module

public import ConjectureLab.CollatzSparseHeightEvertse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Specializing the published interval theorem

Theorem 1.2 and (1.7) of Evertse and Ferretti, Annals of Mathematics
177 (2013), 513–590, DOI 10.4007/annals.2013.177.2.4, are used here
over Q with S = {infinity, 2, 3}. All families of independent rows
of the form (1.6) are permitted. We retain the properness of the
exceptional subspace and its description by zero subsums. No claim
about the locations of the interval endpoints is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset Real

noncomputable section

attribute [local instance] primeFact

variable {n : ℕ}

abbrev Rows (n : ℕ) := Fin n → Fin n → ℚ

def coords : Rows n := fun i j => if i=j then 1 else 0

def replace (o : Fin n) : Rows n := fun i => if i=o then fun _ => 1 else coords i

def evaluateRows (L : Rows n) (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j, L i j * v j

def Allowed (L : Rows n) : Prop :=
  (∀ i, (∃ j, L i = coords j) ∨ L i = fun _ => 1) ∧ LinearIndependent ℚ L

theorem coords_allowed (n : ℕ) : Allowed (coords : Rows n) := by
  refine ⟨fun i => .inl ⟨i,rfl⟩,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c eq i
  have a := congrFun eq i
  simpa [Finset.sum_apply,Pi.smul_apply,coords,mul_ite] using a

theorem replace_allowed (o : Fin n) : Allowed (replace o) := by
  constructor
  · intro i
    by_cases e : i=o
    · exact .inr (by rw [replace,ite_eq_left e])
    exact .inl ⟨i,by rw [replace,ite_eq_right e]⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c eq
  have a := congrFun eq o
  have val (i : Fin n) : replace o i o = coords i o := by
    by_cases e : i=o <;> simp [replace,coords,e]
  have co : c o = 0 := by
    simp only [Finset.sum_apply,Pi.smul_apply,val] at a
    simpa [coords,mul_ite] using a
  have same (i : Fin n) : c i • replace o i = c i • coords i := by
    by_cases e : i=o
    · rw [e,co,zero_smul,zero_smul]
    rw [replace,ite_eq_right e]
  simp_rw [same] at eq
  exact Fintype.linearIndependent_iff.mp (coords_allowed n).2 c eq

theorem coords_evaluate (v : Fin n → ℚ) : evaluateRows coords v = v := by
  funext i
  simp [evaluateRows,coords,ite_mul]

theorem replace_evaluate (o : Fin n) (v : Fin n → ℚ) :
    evaluateRows (replace o) v = rowQ o v := by
  funext i
  by_cases e : i=o
  · simp [evaluateRows,replace,rowQ,e]
  simp [evaluateRows,replace,rowQ,e,coords,ite_mul]

structure Systems (n : ℕ) where
  arch : Rows n
  threeAdic : Rows n
  twoAdic : Rows n
  atArch : Allowed arch
  atThree : Allowed threeAdic
  atTwo : Allowed twoAdic

def chosen (o : Fin n) : Systems n :=
  ⟨coords,coords,replace o,coords_allowed n,coords_allowed n,replace_allowed o⟩

def Systems.height (L : Systems n) (o : Fin n) (w : Triple n) (Q : ℝ) (v : Fin n → ℚ) : ℝ :=
  largest o (fun i => |(evaluateRows L.arch v i:ℝ)| * Q^(-w.arch i)) *
  largest o (fun i => ‖(evaluateRows L.threeAdic v i : PadicAlgCl three.val)‖ * Q^(-w.threeAdic i)) *
  largest o (fun i => ‖(evaluateRows L.twoAdic v i : PadicAlgCl two.val)‖ * Q^(-w.twoAdic i)) *
  outside o v

theorem chosen_height (o : Fin n) (w : Triple n) (Q : ℝ) (v : Fin n → ℚ) :
    (chosen o).height o w Q v = twisted o w Q v := by
  simp only [Systems.height,chosen,coords_evaluate,replace_evaluate,twisted]

def Structured (T : Submodule ℚ (Fin n → ℚ)) : Prop :=
  T ≠ ⊤ ∧ ∃ S : Finset (Finset (Fin n)), ∀ v : Fin n → ℚ,
    v ∈ T ↔ ∀ I ∈ S, ∑ i ∈ I, v i = 0

theorem Structured.equation {T : Submodule ℚ (Fin n → ℚ)} (h : Structured T) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ v ∈ T, ∑ i ∈ I, v i = 0 := by
  obtain ⟨proper,S,eq⟩ := h
  obtain ⟨v,nv⟩ : ∃ v, v ∉ T := by
    by_contra! all
    exact proper (eq_top_iff.mpr (fun x _ => all x))
  rw [eq] at nv
  push Not at nv
  obtain ⟨I,mem,nz⟩ := nv
  refine ⟨I,?_,fun u hu => (eq u).mp hu I mem⟩
  exact nonempty_iff_ne_empty.mpr (fun e => nz (by rw [e,sum_empty]))

def intervalNumber (n : ℕ) (δ : ℝ) : ℝ :=
  10^5 * 2^(2*n) * (n:ℝ)^10 * (δ⁻¹)^2 * log (6*n*δ⁻¹)

/-- External mathematical input. We use rational points, three places
and the exceptional-space equations from the same paper. The omitted
disjointness of the subsets is not needed. -/
def RationalIntervalTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (o : Fin n) (L : Systems n) (w : Triple n), Normalized o w →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ T : Submodule ℚ (Fin n → ℚ), Structured T ∧
      ∃ q : Fin ⌊intervalNumber n δ⌋₊ → ℝ, StrictMono q ∧ (∀ i, (n:ℝ)^(1/δ) ≤ q i) ∧
      ∀ Q : ℝ, 1 ≤ Q →
        (¬{v : Fin n → ℚ | L.height o w Q v ≤ Q^(-δ)} ⊆ (T : Set (Fin n → ℚ))) →
        Q < (n:ℝ)^(1/δ) ∨ ∃ i, q i ≤ Q ∧ Q < q i ^ (δ⁻¹ * log (6*n))

theorem RationalIntervalTheorem.specialize (h : RationalIntervalTheorem) :
    EvertseFerretti := by
  intro n hn o w nw b pb
  have bp : 0 < b := by linarith only [pb]
  obtain ⟨T,st,q,_,lo,cover⟩ := h n hn o (chosen o) w nw (1/b)
    (by positivity) ((div_le_one bp).mpr pb)
  have reciprocal : (1/b)⁻¹=b := by simp
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have logpos := log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 6) one) pb)
  have eq : intervalNumber n (1/b) = 10^5 * 4^n * (n:ℝ)^10 * b^2 * log (6*n*b) := by
    rw [intervalNumber,reciprocal,pow_mul,show (2:ℝ)^2=4 by norm_num]
  have pos : 0 ≤ intervalNumber n (1/b) := by rw [eq]; positivity
  refine ⟨T,st.equation,_,(Nat.floor_le pos).trans_eq eq,q,?_,?_⟩
  · simpa only [one_div,inv_inv] using lo
  intro Q pq
  rintro ⟨v,nv,small⟩
  have hit := cover Q pq (fun sub => nv (sub (a:=v) (by
    change (chosen o).height o w Q v ≤ _
    rwa [chosen_height])))
  simpa only [one_div,inv_inv] using hit

/-! ## Finiteness of the product away from the three selected places -/

theorem unit_of_bound (p : Nat.Primes) {m : ℕ} (pm : 0 < m) (lt : m < p.val) :
    ‖(m : PadicAlgCl p.val)‖ = 1 :=
  local_unit p (p.property.coprime_iff_not_dvd.mpr fun a => lt.not_ge (Nat.le_of_dvd pm a))

theorem rat_unit (p : Nat.Primes) (x : ℚ) (nz : x ≠ 0)
    (lt : x.num.natAbs+x.den < p.val) : ‖(x : PadicAlgCl p.val)‖ = 1 := by
  have a := unit_of_bound p (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr nz))
    (show x.num.natAbs < p.val by omega)
  have b := unit_of_bound p (Rat.den_pos x) (show x.den < p.val by omega)
  rw [Rat.cast_def,norm_div,← norm_natAbs,a,b,div_one]

def supportBound (v : Fin n → ℚ) : ℕ := ∑ i, ((v i).num.natAbs + (v i).den)

theorem beyond_bound (o : Fin n) (v : Fin n → ℚ) (nz : v ≠ 0)
    (p : Nat.Primes) (large : supportBound v < p.val) :
    largest o (fun i => ‖(v i : PadicAlgCl p.val)‖) = 1 := by
  have unit (i : Fin n) (h : v i ≠ 0) : ‖(v i : PadicAlgCl p.val)‖ = 1 := by
    apply rat_unit p _ h
    exact lt_of_le_of_lt (single_le_sum (f:=fun j => (v j).num.natAbs + (v j).den)
      (fun _ _ => Nat.zero_le _) (mem_univ i)) large
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  apply le_antisymm
  · obtain ⟨j,hj⟩ := attains o (fun i => ‖(v i : PadicAlgCl p.val)‖)
    rw [hj]
    by_cases h : v j = 0
    · simp [h]
    exact (unit j h).le
  rw [← unit i hi]
  exact le_sup' (f:=fun j => ‖(v j : PadicAlgCl p.val)‖) (mem_univ i)

def supportedPrimes (v : Fin n → ℚ) : Finset Nat.Primes :=
  (range (supportBound v+1)).subtype Nat.Prime

theorem outside_finite (o : Fin n) (v : Fin n → ℚ) (nz : v ≠ 0) :
    outside o v =
      ∏ p ∈ supportedPrimes v, if p ∈ places then (1:ℝ)
        else largest o (fun i => ‖(v i : PadicAlgCl p.val)‖) := by
  apply tprod_eq_prod
  intro p hp
  split
  · rfl
  exact beyond_bound o v nz p (lt_of_not_ge fun bad =>
    hp (mem_subtype.mpr (mem_range.mpr (Nat.lt_succ_of_le bad))))

end
end ConjectureLab.Collatz.Sparse.HeightGrid
