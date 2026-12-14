module

public import ConjectureLab.ShiftedArraysHankel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The two determinant signs in A250351

Restrict the reflected transfer power to the three allowed prefixes.
One or two positions common to the input and output split the resulting
matrix into blocks of smaller width. Only the blocks for unchanged common
positions contribute to the determinant.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Window Orbit ColumnSeries
open scoped Classical

namespace Hankel

variable {n r : ℕ}

/-- The form on the fixed coordinate complement after r steps. -/
def block (n r : ℕ) : Matrix (Fin (d (n+2))) (Fin (d (n+2))) ℤ :=
  (transfer (n+2) ^ r).submatrix (index n) (mirror ∘ index n)

theorem block_symmetric (n r : ℕ) : (block n r)ᵀ = block n r := by
  ext i j
  simpa [block] using power_mirror r (index n i) (mirror (index n j))

/-! ## Removing a position that must stay vacant -/

private def cut : ℕ → V → V
  | 0, p => branch p true
  | i+1, p => fun
    | [] => 0
    | b :: s => cut i (branch p b) s

private theorem cut_branch (i : ℕ) (p : V) (b : Bool) :
    branch (cut (i+1) p) b = cut i (branch p b) := rfl

private theorem cut_apply (xs ys : List Bool) (p : V) :
    cut xs.length p (xs ++ ys) = p (xs ++ true :: ys) := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih => exact ih (branch p b)

private theorem cut_fill (xs ys : List Bool) (p : V) (c : ℕ) (h : ys ≠ []) :
    fill c p (xs ++ true :: ys) = fill c (cut xs.length p) (xs ++ ys) := by
  induction xs generalizing c p with
  | nil => simp [fill_cons _ _ _ _ h, cut]
  | cons b xs ih =>
    rw [List.length_cons, List.cons_append, List.cons_append,
      fill_cons _ _ _ _ (by simp), fill_cons _ _ _ _ (by simp [h]),
      cut_branch, cut_branch, ih, ih]

private theorem cut_steps (i : ℕ) (p : V) (hi : i+r ≤ n) (hn : 0 < n) :
    vec n (cut i (step^[r] p)) = vec n (step^[r] (cut (i+r) p)) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (by omega),
      vec_steps _ hn, vec_steps _ hn]
    congr 1
    apply (vec_congr _ _).mpr
    intro s hs
    let xs := s.take (i+r)
    let ys := s.drop (i+r)
    have hl : xs.length = i+r := by simp [xs, hs]; omega
    have h : ys ≠ [] := by
      intro e
      have : ys.length = 0 := by rw [e]; rfl
      simp [ys, hs] at this
      omega
    have e : xs ++ ys = s := List.take_append_drop _ _
    rw [← e, ← Nat.add_assoc, ← hl, cut_apply]
    simp only [step, Pi.add_apply, cut_branch, cut_fill _ _ _ _ h]

private def point (s : List Bool) : V := fun t => if t = s then 1 else 0

private theorem cut_point (xs ys : List Bool) (b : Bool) :
    cut xs.length (point (xs ++ b :: ys)) = if b then point (xs ++ ys) else 0 := by
  have z (j : ℕ) : cut j 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext t
      cases t with
      | nil => rfl
      | cons a t => exact congrFun ih t
  induction xs with
  | nil => cases b <;> funext t <;> simp [cut, point, branch]
  | cons a xs ih =>
    funext t
    cases t with
    | nil => cases b <;> simp [cut, point]
    | cons c t =>
      by_cases h : c = a
      · subst c
        have he (s) : branch (point (a :: s)) a = point s := by
          funext l; simp [branch, point]
        simp only [List.length_cons, List.cons_append, cut, he, ih]
        cases b <;> simp [point]
      · have he (s) : branch (point (a :: s)) c = 0 := by
          funext l; simp [branch, point, h]
        simp only [List.length_cons, List.cons_append, cut, he, z]
        cases b <;> simp [point, h]

private def value (r : ℕ) (s t : List Bool) := (step^[r] (point s)) (reflect t)

private theorem entry (r : ℕ) (s t : State n) (hn : 0 < n) :
    value r (List.ofFn s) (List.ofFn t) = (transfer n ^ r) s (mirror t) := by
  rw [value, ← mirror_list]
  change vec n (step^[r] (point (List.ofFn s))) (mirror t) = _
  rw [vec_steps _ hn]
  simp [vec, point, vecMul, dotProduct, List.ofFn_injective.eq_iff]

private theorem swap_value {s t : List Bool} (h : s.length = t.length) (hs : 0 < s.length) :
    value r s t = value r t s := by
  obtain ⟨u, hu⟩ : ∃ u : State s.length, List.ofFn u = t := by
    rw [h]
    exact ⟨t.get, List.ofFn_get t⟩
  conv_lhs => rw [← List.ofFn_get s, ← hu, entry _ _ _ hs]
  conv_rhs => rw [← List.ofFn_get s, ← hu, entry _ _ _ hs]
  simpa using (power_mirror r s.get (mirror u)).symm

private theorem strip (s t u v : List Bool) (a : Bool) (hr : 0 < r)
    (hs : s.length = r+v.length) (ht : t.length = r+u.length) :
    value r (s ++ a :: u) (t ++ false :: v) =
      if a then value r (s ++ u) (t ++ v) else 0 := by
  have e : reflect (t ++ false :: v) = reflect v ++ true :: reflect t := by
    simp [reflect]
  have f : reflect (t ++ v) = reflect v ++ reflect t := by simp [reflect]
  have h : (reflect v).length + r = s.length := by simp [reflect]; omega
  have hn : 0 < s.length+u.length := by omega
  have he := cut_steps (reflect v).length (point (s ++ a :: u)) (r := r)
    (n := s.length+u.length) (by omega) hn
  rw [h, cut_point] at he
  rw [value, e, ← cut_apply (reflect v) (reflect t) (step^[r] (point (s ++ a :: u))), (vec_congr _ _).mp he _ (by simp [reflect]; omega)]
  cases a
  · have h₀ (b : Bool) : branch (0 : V) b = 0 := rfl
    have z : step 0 = 0 := by rw [step, h₀, h₀, fill_zero, fill_zero, add_zero]
    simp [Function.iterate_fixed z]
  · simp [value, f]

/-! ## Ordering the three allowed prefixes -/

abbrev Ix (n : ℕ) := Fin (d (n+2))

private def code (n : ℕ) (i : Ix n) := List.ofFn (index n i)

@[simp] private theorem code_length (i : Ix n) : (code n i).length = n+2 := List.length_ofFn

private def validCode (s : List Bool) := ∀ w, s ≠ true :: false :: w

private theorem code_valid (i : Ix n) : validCode (code n i) := by
  intro w he
  have hl : w.length = n := by
    have h := code_length i
    rw [he] at h
    simp at h
    omega
  apply (coordinates n i).property
  have hw : ∃ v : State n, List.ofFn v = w := by
    rw [← hl]
    exact ⟨w.get, List.ofFn_get w⟩
  obtain ⟨v,hv⟩ := hw
  refine ⟨v, List.ofFn_injective ?_⟩
  rw [list_prepend, list_prepend, hv]
  exact he.symm

private theorem code_snoc (i : Ix n) (b : Bool) : validCode (code n i ++ [b]) := by
  have h := code_valid i
  have hl := code_length i
  generalize code n i = s at *
  match s with
  | [] | [_] => simp at hl
  | a :: c :: s =>
    cases a <;> cases c <;> simp_all [validCode]

private theorem code_equiv {ι : Type} [Fintype ι] (f : ι → List Bool)
    (hl : ∀ i, (f i).length = n+2) (hv : ∀ i, validCode (f i))
    (hi : Function.Injective f) (hc : Fintype.card ι = d (n+2)) :
    ∃ e : ι ≃ Ix n, ∀ i, code n (e i) = f i := by
  have exists_i (i : ι) : ∃ j : Ix n, code n j = f i := by
    obtain ⟨s, hs⟩ : ∃ s : State (n+2), List.ofFn s = f i := by
      rw [← hl i]
      exact ⟨(f i).get, List.ofFn_get _⟩
    have h : ¬excluded n s := by
      rintro ⟨w, rfl⟩
      apply hv i (List.ofFn w)
      rw [← hs, list_prepend, list_prepend]
    refine ⟨(coordinates n).symm ⟨s,h⟩, ?_⟩
    simp only [code, index, Equiv.apply_symm_apply, hs]
  choose g hg using exists_i
  have bij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j h => hi (by rw [← hg i, ← hg j, h]), by simp [Ix, hc]⟩
  exact ⟨Equiv.ofBijective g bij, hg⟩

private theorem double_order (n : ℕ) :
    ∃ e : (Ix n ⊕ Ix n) ≃ Ix (n+1),
      (∀ i, code (n+1) (e (.inl i)) = code n i ++ [false]) ∧
      (∀ i, code (n+1) (e (.inr i)) = code n i ++ [true]) := by
  let f : Ix n ⊕ Ix n → List Bool :=
    Sum.elim (fun i => code n i ++ [false]) (fun i => code n i ++ [true])
  have hi (i j : Ix n) (h : code n i = code n j) : i = j :=
    (coordinates n).injective (Subtype.ext (List.ofFn_injective h))
  have hf : Function.Injective f := by
    rintro (i|i) (j|j) h <;>
      obtain ⟨h₁,h₂⟩ := List.append_inj (s₁ := code n i) (s₂ := code n j)
        (by exact h) (by simp) <;> simp_all [f] <;> exact hi _ _ h₁
  have hc : Fintype.card (Ix n ⊕ Ix n) = d (n+1+2) := by
    simp [Ix, d, pow_succ]
    omega
  obtain ⟨e, he⟩ := code_equiv (n := n+1) f (by rintro (i|i) <;> simp [f])
    (by rintro (i|i) <;> exact code_snoc i _) hf hc
  exact ⟨e, fun i => he (.inl i), fun i => he (.inr i)⟩

private theorem as_value (n r : ℕ) (i j : Ix n) :
    block n r i j = value r (code n i) (code n j) :=
  (entry _ _ _ (by omega)).symm

/-! ## Determinants with one and two common positions -/

private def view (n : ℕ) (x y : List Bool) : Matrix (Ix n) (Ix n) ℤ :=
  Matrix.of fun i j => value (n+2) (code n i ++ x) (code n j ++ y)

private theorem view_swap (n : ℕ) {x y : List Bool} (h : x.length = y.length) :
    view n x y = (view n y x)ᵀ := by
  ext i j
  exact swap_value (by simp [h]) (by simp)

private theorem view_one (n : ℕ) (a : Bool) :
    view n [a] [false] = if a then block n (n+2) else 0 := by
  ext i j
  have e := strip (code n i) (code n j) [] [] a (show 0 < n+2 by omega) (by simp) (by simp)
  cases a <;> simpa [view, as_value] using e

private theorem view_first (n : ℕ) (a b c : Bool) :
    view n [a,b] [false,c] = if b then view n [a] [c] else 0 := by
  ext i j
  have e := strip (code n i ++ [a]) (code n j) [] [c] b (show 0 < n+2 by omega)
    (by simp) (by simp)
  cases b <;> simpa [view] using e

private theorem view_last (n : ℕ) (a b c : Bool) :
    view n [a,b] [c,false] = if a then view n [b] [c] else 0 := by
  ext i j
  have e := strip (code n i) (code n j ++ [c]) [b] [] a (show 0 < n+2 by omega)
    (by simp) (by simp)
  cases a <;> simpa [view] using e

private theorem crossed {ι : Type} [Fintype ι] [DecidableEq ι] (E X : Matrix ι ι ℤ) :
    (fromBlocks 0 E E X).det = (-1)^Fintype.card ι * E.det^2 := by
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 0 1 (-1) 0
  have hj : J.det = 1 := by
    let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
    let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 0 (-1) 1
    have e : J = U * L * U := by simp [J, U, L, fromBlocks_multiply]
    rw [e, det_mul, det_mul]
    simp [U, L]
  conv_lhs => rw [← one_mul (fromBlocks 0 E E X).det, ← hj, ← det_mul]
  simp [J, fromBlocks_multiply, det_neg]
  ring

private theorem block_sq (n : ℕ) : (block n (n+2)).det ^ 2 = 1 := by
  have hu : IsUnit (block n (n+2)).det := minor_unit n
  rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num

/-- Leaving one position common to the two windows. -/
theorem block_one (n : ℕ) :
    (block (n+1) (n+2)).det = (-1)^d (n+2) := by
  obtain ⟨e, h₀, h₁⟩ := double_order n
  have eq : (block (n+1) (n+2)).submatrix e e =
      fromBlocks (view n [false] [false]) (view n [false] [true])
        (view n [true] [false]) (view n [true] [true]) := by
    ext (i|i) (j|j) <;> simp only [submatrix_apply, as_value, h₀, h₁] <;> rfl
  rw [← det_submatrix_equiv_self e, eq,
    view_swap n (x := [false]) (y := [true]) rfl, view_one, view_one]
  simp only [Bool.false_eq_true, ↓reduceIte, block_symmetric, crossed, block_sq, Fintype.card_fin,
    mul_one]

abbrev Four (ι : Type) := (ι ⊕ ι) ⊕ (ι ⊕ ι)

/-- Put the two constant suffixes together and the mixed ones together. -/
private def regroup (ι : Type) : Equiv.Perm (Four ι) where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl))
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inl))
    (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr))
  left_inv := by rintro ((x|x)|(x|x)) <;> rfl
  right_inv := by rintro ((x|x)|(x|x)) <;> rfl

private theorem four_order (n : ℕ) :
    ∃ e : Four (Ix n) ≃ Ix (n+2),
      (∀ i, code (n+2) (e (.inl (.inl i))) = code n i ++ [false,false]) ∧
      (∀ i, code (n+2) (e (.inl (.inr i))) = code n i ++ [true,true]) ∧
      (∀ i, code (n+2) (e (.inr (.inl i))) = code n i ++ [true,false]) ∧
      (∀ i, code (n+2) (e (.inr (.inr i))) = code n i ++ [false,true]) := by
  obtain ⟨u, u₀, u₁⟩ := double_order n
  obtain ⟨v, v₀, v₁⟩ := double_order (n+1)
  refine ⟨((regroup _).trans (u.sumCongr u)).trans v, ?_, ?_, ?_, ?_⟩ <;>
    intro i <;> simp [regroup, u₀, u₁, v₀, v₁]

private theorem four_det {ι : Type} [Fintype ι] [DecidableEq ι]
    (E A B C D X : Matrix ι ι ℤ) (he : E.det ^ 2 = 1) :
    (fromBlocks (fromBlocks 0 E E X) (fromBlocks 0 0 A B)
      (fromBlocks 0 C 0 D) (fromBlocks E 0 0 E)).det = (-1)^Fintype.card ι := by
  let T := fromBlocks E 0 0 E
  have ht : T.det = 1 := by rw [det_fromBlocks_zero₂₁, ← sq, he]
  have hu : IsUnit T := by rw [Matrix.isUnit_iff_isUnit_det, ht]; exact isUnit_one
  let _ : Invertible T := hu.invertible
  have sub (Y : Matrix ι ι ℤ) :
      fromBlocks 0 E E X - fromBlocks 0 0 0 Y = fromBlocks 0 E E (X-Y) := by
    ext (i|i) (j|j) <;> simp
  rw [det_fromBlocks₂₂, ht, one_mul, ← fromBlocks_toBlocks (⅟T)]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    sub, crossed, he, mul_one]

/-- At width n+4 after n+2 steps, group the states by their last two bits. -/
theorem four_split (n : ℕ) :
    let E := block n (n+2)
    ∃ (e : Four (Ix n) ≃ Ix (n+2)) (X A B C D : Matrix (Ix n) (Ix n) ℤ),
      (block (n+2) (n+2)).submatrix e e =
        fromBlocks (fromBlocks 0 E E X) (fromBlocks 0 0 A B)
          (fromBlocks 0 C 0 D) (fromBlocks E 0 0 E) := by
  intro E
  obtain ⟨e, h₀, h₁, h₂, h₃⟩ := four_order n
  let V := view n
  have h : view n [false] [true] = E := by
    rw [view_swap n (x := [false]) (y := [true]) rfl, view_one]
    exact block_symmetric _ _
  have p : view n [false,false] [true,true] = E := by
    rw [view_swap n (x := [false,false]) (y := [true,true]) rfl, view_first]
    simp [view_one, block_symmetric, E]
  have q : view n [false,false] [false,true] = 0 := by
    rw [view_first]; rfl
  have z : view n [false,false] [true,false] = 0 := by
    rw [view_last]; rfl
  have eq : (block (n+2) (n+2)).submatrix e e =
      fromBlocks (fromBlocks 0 E E (V [true,true] [true,true]))
        (fromBlocks 0 0 (V [true,true] [true,false]) (V [true,true] [false,true]))
        (fromBlocks 0 (V [true,false] [true,true]) 0 (V [false,true] [true,true]))
        (fromBlocks E 0 0 E) := by
    have m : (block (n+2) (n+2)).submatrix e e =
        fromBlocks (fromBlocks (V [false,false] [false,false]) (V [false,false] [true,true])
          (V [true,true] [false,false]) (V [true,true] [true,true]))
        (fromBlocks (V [false,false] [true,false]) (V [false,false] [false,true])
          (V [true,true] [true,false]) (V [true,true] [false,true]))
        (fromBlocks (V [true,false] [false,false]) (V [true,false] [true,true])
          (V [false,true] [false,false]) (V [false,true] [true,true]))
        (fromBlocks (V [true,false] [true,false]) (V [true,false] [false,true])
          (V [false,true] [true,false]) (V [false,true] [false,true])) := by
      ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;>
        simp only [submatrix_apply, as_value, h₀, h₁, h₂, h₃] <;> rfl
    rw [m]
    simp only [V, p, q, z, view_first, view_last, h, view_one, Bool.false_eq_true,
      ↓reduceIte, E]
  exact ⟨e, _, _, _, _, _, eq⟩

/-- Leaving two positions common to the two windows. -/
theorem block_two (n : ℕ) :
    (block (n+2) (n+2)).det = (-1)^d (n+2) := by
  obtain ⟨e, X, A, B, C, D, eq⟩ := four_split n
  rw [← det_submatrix_equiv_self e, eq, four_det _ _ _ _ _ _ (block_sq n), Fintype.card_fin]

/-! ## The two base widths -/

private def short : Fin 3 → List Bool := ![[true,true], [false,true], [false,false]]

private theorem short_order :
    ∃ e : Fin 3 ≃ Ix 0, ∀ i, code 0 (e i) = short i := by
  apply code_equiv
  · decide +kernel
  · intro i w
    fin_cases i <;> simp [short]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · rfl

theorem two_entries :
    ∃ e : Fin 3 ≃ Ix 0,
      (block 0 1).submatrix e e = !![0,1,1; 1,1,1; 1,1,0] ∧
      (block 0 2).submatrix e e = !![2,3,2; 3,4,2; 2,2,1] := by
  obtain ⟨e, he⟩ := short_order
  have eval (r : ℕ) : (block 0 r).submatrix e e =
      Matrix.of fun i j => value r (short i) (short j) := by
    ext i j
    rw [submatrix_apply, as_value, he, he, of_apply]
  refine ⟨e, ?_, ?_⟩ <;> rw [eval] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> decide +kernel

theorem base_two : (block 0 1).det = 1 ∧ (block 0 2).det = -1 := by
  obtain ⟨e, h₁, h₂⟩ := two_entries
  rw [← det_submatrix_equiv_self e (block 0 1), ← det_submatrix_equiv_self e (block 0 2),
    h₁, h₂, det_fin_three, det_fin_three]
  decide +kernel

theorem three_blocks :
    ∃ (e : (Fin 3 ⊕ Fin 3) ≃ Ix 1) (T : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℤ),
      T.det = 1 ∧ (block 1 1).submatrix e e =
        T * fromBlocks !![0,0,1; 0,1,1; 1,1,1] 0 0 !![0,1,0; 1,2,1; 0,1,1] * Tᵀ := by
  obtain ⟨u, hu⟩ := short_order
  obtain ⟨v, h₀, h₁⟩ := double_order 0
  let e := ((Equiv.sumComm (Fin 3) (Fin 3)).trans (u.sumCongr u)).trans v
  let f : Fin 3 ⊕ Fin 3 → List Bool :=
    Sum.elim (fun i => short i ++ [true]) (fun i => short i ++ [false])
  have he (i) : code 1 (e i) = f i := by cases i <;> simp [e, f, h₀, h₁, hu]
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,1; 0,1,1; 1,1,1]
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,1; 1,1,1; 0,0,0]
  let C : Matrix (Fin 3) (Fin 3) ℤ := !![-1,1,0; -1,0,1; -1,0,1]
  let D : Matrix (Fin 3) (Fin 3) ℤ := !![0,1,0; 1,2,1; 0,1,1]
  have h : (block 1 1).submatrix e e =
      fromBlocks 1 0 C 1 * fromBlocks A B 0 D := by
    rw [fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero]
    ext i j
    rw [submatrix_apply, as_value, he, he]
    cases i <;> cases j <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
      rename_i i j <;> unfold f <;> dsimp only [A, B, C, D] <;>
      fin_cases i <;> fin_cases j <;> decide +kernel
  have hb : A * Cᵀ = B := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    unfold A B C
    fin_cases i <;> fin_cases j <;> decide +kernel
  refine ⟨e, fromBlocks 1 0 C 1, by simp, ?_⟩
  rw [h, Matrix.mul_assoc]
  congr 1
  change fromBlocks A B 0 D = fromBlocks A 0 0 D * _
  simp [fromBlocks_transpose, fromBlocks_multiply, hb]

theorem base_three : (block 1 1).det = 1 := by
  obtain ⟨e, T, ht, he⟩ := three_blocks
  rw [← det_submatrix_equiv_self e, he, det_mul, det_mul, det_transpose, ht,
    det_fromBlocks_zero₂₁, det_fin_three, det_fin_three]
  decide +kernel

end Hankel
end ConjectureLab.ShiftedArraysTable
