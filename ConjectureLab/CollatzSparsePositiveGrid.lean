module

public import ConjectureLab.CollatzSparsePositiveExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Cyclic cancellation in the local exponents

The even-count list in the 2-adic inequalities is the cyclic shift
of the list at infinity. The last value is charged to the sum row.
This saves one coordinate and removes any loss from cutting a prefix.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Finset Real HeightIncrements

noncomputable section

variable {n d x t : ℕ}

def prior (i : Fin n) : Fin n :=
  ⟨if i.val=0 then n-1 else i.val-1,by split <;> omega⟩

theorem prior_injective : Function.Injective (@prior n) := by
  intro i j h
  have a := congrArg Fin.val h
  simp only [prior] at a
  apply Fin.ext
  split_ifs at a <;> omega

theorem prior_sum (A : Fin n → ℝ) : (∑ i, A (prior i)) = ∑ i, A i :=
  Equiv.sum_comp (Equiv.ofBijective prior (Finite.injective_iff_bijective.mp prior_injective)) A

abbrev Profile := Fin 4096

def width (j : Profile) : ℝ := 3 * Mode.evenShare j / 4

theorem width_pos (j : Profile) : 0 < width j :=
  div_pos (mul_pos (by norm_num) (Mode.even_pos _)) (by norm_num)

abbrev Indices (n : ℕ) := (Fin n → ℕ) × (Fin n → ℕ)

def make (pn : 0 < n) (j : Profile) (p : Indices n) : Grid n where
  first := ⟨0,pn⟩
  A := fun i => width j * p.1 i / n
  B := fun i => Mode.b (.inl j) * p.2 i / n
  a := width j
  b := Mode.b (.inl j)
  c := Mode.c (.inl j)
  d := 1 - Mode.evenShare j

def levels (G : Grid n) : Triple n :=
  ⟨fun i => G.A i - (gamma-1)*G.B i + G.a/n + G.flags i,
   fun i => gamma*(G.B i + G.b/n),
   fun i => -G.A (prior i) - G.B i - if i=G.first then G.d else 0⟩

structure Valid (G : Grid n) : Prop where
  dim : 2 ≤ n
  nA : ∀ i, 0 ≤ G.A i
  nB : ∀ i, 0 ≤ G.B i
  sums : ∀ i, G.A i + G.B i ≤ 1
  cost : 0 ≤ G.c ∧ G.c ≤ 1
  saved : 0 ≤ G.d ∧ G.d ≤ 1
  balance : G.a + gamma*G.b + G.c - G.d ≤ -(1/1024)

variable {G : Grid n}

theorem Valid.total (ok : Valid G) :
    mean (levels G).arch + mean (levels G).threeAdic + mean (levels G).twoAdic ≤
      -(1/1024)/(n:ℝ) := by
  have hn : (n:ℝ) ≠ 0 := by
    have h := ok.dim
    exact_mod_cast (show n ≠ 0 by omega)
  have eq (i : Fin n) :
      (levels G).arch i + (levels G).threeAdic i + (levels G).twoAdic i =
      (G.A i-G.A (prior i)) + (G.a + gamma*G.b)/(n:ℝ) +
        (if i=G.first then G.c-G.d else 0) := by
    simp only [levels,Grid.flags]
    split <;> ring
  unfold mean
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  simp only [eq,sum_add_distrib,sum_sub_distrib,prior_sum,sub_self,zero_add,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn,sum_ite_eq',mem_univ,ite_true]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  linarith only [ok.balance]

theorem Valid.admissible (ok : Valid G) : Admissible (levels G).weights := by
  have pn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) ok.dim
  obtain ⟨lo,hi⟩ := gamma_range
  have flags (i : Fin n) : 0 ≤ G.flags i ∧ G.flags i ≤ 1 := by
    unfold Grid.flags
    split
    · exact ok.cost
    norm_num
  have arch (i j : Fin n) : (levels G).arch i - (levels G).arch j ≤ 3 := by
    simp only [levels]
    linarith only [ok.nA i,ok.nA j,ok.nB i,ok.nB j,ok.sums i,ok.sums j,
      (flags i).2,(flags j).1,mul_le_mul_of_nonneg_right lo (ok.nB i),
      mul_le_mul_of_nonneg_right hi (ok.nB j)]
  have third (i j : Fin n) : (levels G).threeAdic i - (levels G).threeAdic j ≤ 2 := by
    simp only [levels]
    linarith only [ok.nA i,ok.nB i,ok.nB j,ok.sums i,
      mul_le_mul_of_nonneg_right hi (ok.nB i),mul_le_mul_of_nonneg_right lo (ok.nB j)]
  have bound (i : Fin n) : -3 ≤ (levels G).twoAdic i ∧ (levels G).twoAdic i ≤ 0 := by
    simp only [levels]
    split <;> constructor <;> linarith only [ok.saved.1,ok.saved.2,ok.nA i,ok.nB i,
      ok.nA (prior i),ok.nB (prior i),ok.sums i,ok.sums (prior i)]
  have second (i j : Fin n) : (levels G).twoAdic i - (levels G).twoAdic j ≤ 3 :=
    by linarith only [(bound i).2,(bound j).1]
  refine ⟨center_sum pn _,center_sum pn _,center_sum pn _,?_⟩
  intro i j k
  change center (levels G).arch i + center (levels G).threeAdic j +
      center (levels G).twoAdic k ≤ 1
  linarith only [center_bound pn _ i _ (arch i),center_bound pn _ j _ (third j),
    center_bound pn _ k _ (second k)]

namespace Table

variable (T : Table n d x t) (j : Profile)

def rounded : Indices n :=
  (fun i => tick n t (width j) (T.E i),fun i => tick n t (Mode.b (.inl j)) (T.O i))

def grid : Grid n := make T.pos j (T.rounded j)

structure Fits : Prop where
  dim : 2 ≤ n
  long : 0 < t
  evens : ((t-oddSteps t x:ℕ):ℝ) ≤ t * Mode.evenShare j
  odds : (oddSteps t x:ℝ) ≤ t * Mode.oddShare j
  cost : h x < t * Mode.c (.inl j)

theorem even_bounds (fit : Fits (n:=n) (x:=x) (t:=t) j) (i : Fin n) :
    t * (T.grid j).A i ≤ T.E i ∧
      (T.E i:ℝ) ≤ t * ((T.grid j).A i + (T.grid j).a/n) :=
  tick_bounds T.pos fit.long (width_pos j) _

theorem odd_bounds (fit : Fits (n:=n) (x:=x) (t:=t) j) (i : Fin n) :
    t * (T.grid j).B i ≤ T.O i ∧
      (T.O i:ℝ) ≤ t * ((T.grid j).B i + (T.grid j).b/n) :=
  tick_bounds T.pos fit.long (Mode.b_pos (.inl j)) _

theorem valid (fit : Fits (n:=n) (x:=x) (t:=t) j) : Valid (T.grid j) := by
  have pa := width_pos j
  have pb := Mode.b_pos (.inl j)
  have pt : (0:ℝ)<t := by exact_mod_cast fit.long
  refine ⟨fit.dim,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simp only [grid,make]
    positivity
  · intro i
    simp only [grid,make]
    positivity
  · intro i
    apply (mul_le_mul_iff_right₀ pt).mp
    have e := T.evens i i.isLt
    have o := T.odds i i.isLt
    have u := oddSteps_le t x
    have s : (T.E i:ℝ) + T.O i ≤ t := by exact_mod_cast (show T.E i+T.O i ≤ t by omega)
    linarith only [(T.even_bounds j fit i).1,(T.odd_bounds j fit i).1,s]
  · refine ⟨?_,(Mode.c_cap (.inl j)).trans (by norm_num)⟩
    exact le_of_lt (pos_of_mul_pos_right ((h_nonneg x).trans_lt fit.cost) pt.le)
  · change 0 ≤ 1-Mode.evenShare j ∧ 1-Mode.evenShare j ≤ 1
    have b : (j.val:ℝ)<4096 := by exact_mod_cast j.isLt
    have u : (j.val:ℝ)+1≤4096 := by exact_mod_cast (show j.val+1≤4096 from j.isLt)
    unfold Mode.evenShare
    constructor <;> linarith only [u,Nat.cast_nonneg (α:=ℝ) j.val]
  simp only [grid,make,width,Mode.c,Mode.a]
  linarith

end Table

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
