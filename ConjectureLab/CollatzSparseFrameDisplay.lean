module

public import ConjectureLab.CollatzSparseFrameSums
public import ConjectureLab.CollatzSparseScaleInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The three local rows as a common coordinate arrangement

The first and second places omit the added coordinate. At the third
place the new coordinate and the replaced row exchange roles.
Negating the sum does not change its 2-adic norm. We retain the
full numerical exponent before grouping.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Frames

open Finset Real

noncomputable section

attribute [local instance] primeFact

variable {ι : Type} [Fintype ι] {n t : ℕ}

def triple {α : Type} (a b c : α) : Fin 3 → α :=
  Fin.cons a (Fin.cons b (fun _ => c))

def magnitude : Fin 3 → ℤ → ℝ :=
  triple (fun z => |(z:ℝ)|) (fun z => ‖(z : PadicAlgCl three.val)‖)
    (fun z => ‖(z : PadicAlgCl two.val)‖)

/-- Logarithmic height test on every choice of a retained row at
each place. Further places contribute at most one on integers. -/
def Tiny (L : Layout ι) (x : ι → ℤ) (s δ : ℝ) : Prop :=
  ∀ i : Fin 3 → ι, (∀ v, i v ≠ (L v).skip) →
    (∑ v, log (magnitude v (x (i v)))) ≤ s * ((∑ v, (L v).w (i v)) - δ)

def Displays (F : Frame (Fin (n+1))) (w : Fin n → ℝ) (e : Equiv.Perm (Fin (n+1))) :
    Prop :=
  F.skip = e 0 ∧ (∀ i : Fin n, F.w (e i.succ) = w i) ∧ ∀ j, ∃ i, F.w j = w i

theorem display (o : Fin n) (w : Fin n → ℝ) (zero : (∑ i, w i) = 0)
    (e : Equiv.Perm (Fin (n+1))) : ∃ F, Displays F w e := by
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup' (s:=univ) ⟨o,mem_univ _⟩ w
  let g : Fin (n+1) → Fin n := Fin.cons a id
  let f : Fin (n+1) → ℝ := fun i => w (g (e.symm i))
  have high (i : Fin (n+1)) : f i ≤ f (e 0) := by
    simp only [f,e.symm_apply_apply,show g 0=a from rfl]
    rw [← top]
    exact le_sup' _ (mem_univ _)
  have total : (∑ i, f i) = f (e 0) := by
    rw [← Equiv.sum_comp e f,Fin.sum_univ_succ]
    have eq (i : Fin n) : f (e i.succ)=w i := by
      simp only [f,e.symm_apply_apply,g,Fin.cons_succ,id_eq]
    simp only [eq,zero,add_zero]
  refine ⟨⟨e 0,f,high,total⟩,rfl,?_,fun i => ⟨_,rfl⟩⟩
  intro i
  change f (e i.succ)=w i
  simp only [f,e.symm_apply_apply,g,Fin.cons_succ,id_eq]

theorem Displays.retained {F : Frame (Fin (n+1))} {w : Fin n → ℝ}
    {e : Equiv.Perm (Fin (n+1))} (h : Displays F w e)
    {j : Fin (n+1)} (active : j≠F.skip) :
    ∃ i : Fin n, j=e i.succ ∧ F.w j=w i := by
  obtain ⟨u,rfl⟩ := e.surjective j
  cases u using Fin.cases with
  | zero => exact (active h.1.symm).elim
  | succ u => exact ⟨u,rfl,h.2.1 u⟩

theorem swapped (o i : Fin n) (z : Fin n → ℤ) :
    magnitude 2 (extend z (Equiv.swap 0 o.succ i.succ)) =
      ‖(row o z i : PadicAlgCl two.val)‖ := by
  change ‖(extend z (Equiv.swap 0 o.succ i.succ) : PadicAlgCl two.val)‖ = _
  by_cases a : i=o
  · subst i
    rw [Equiv.swap_apply_right,row,ite_eq_left (rfl : o=o),extend,Fin.cons_zero,Int.cast_neg,norm_neg]
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    ((Fin.succ_injective n).ne a),row,ite_eq_right a,extend,Fin.cons_succ]

theorem present {w : Triple n} {z : Fin n → ℤ} {o : Fin n}
    (norm : RangeNormalized w) (small : Small o w t z) :
    ∃ L : Layout (Fin (n+1)), Normalized L ∧
      (L 0).skip=0 ∧ (L 1).skip=0 ∧ (L 2).skip=o.succ ∧
      Tiny L (extend z) (log (parameter t)) (1/(8192*(n:ℝ))) := by
  obtain ⟨A,a⟩ := display o w.arch norm.1 (Equiv.refl _)
  obtain ⟨B,b⟩ := display o w.threeAdic norm.2.1 (Equiv.refl _)
  obtain ⟨C,c⟩ := display o w.twoAdic norm.2.2.1 (Equiv.swap 0 o.succ)
  refine ⟨triple A B C,?_,a.1,b.1,c.1.trans (Equiv.swap_apply_left _ _),?_⟩
  · intro i j
    obtain ⟨p,ap⟩ := a.2.2 (i 0)
    obtain ⟨q,bq⟩ := b.2.2 (i 1)
    obtain ⟨r,cr⟩ := c.2.2 (i 2)
    obtain ⟨u,au⟩ := a.2.2 (j 0)
    obtain ⟨v,bv⟩ := b.2.2 (j 1)
    obtain ⟨l,cl⟩ := c.2.2 (j 2)
    rw [Fin.sum_univ_three]
    change A.w (i 0) - A.w (j 0) + (B.w (i 1) - B.w (j 1)) +
      (C.w (i 2) - C.w (j 2)) ≤ _
    rw [ap,au,bq,bv,cr,cl]
    exact norm.2.2.2 _ _ _ _ _ _
  intro i hi
  obtain ⟨p,ap,ep⟩ := a.retained (hi 0)
  obtain ⟨q,bq,eq⟩ := b.retained (hi 1)
  obtain ⟨r,cr,er⟩ := c.retained (hi 2)
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  change _ ≤ _ * (A.w (i 0)+B.w (i 1)+C.w (i 2)-_)
  rw [ep,eq,er,ap,bq,cr,swapped,parameter,log_pow,Nat.cast_mul,Nat.cast_ofNat,
    div_mul_eq_div_div]
  exact small p q r

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Frames
