module

public import ConjectureLab.CollatzSparsePositiveLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The grid count for paired runs

The two even and odd lists require at most 5^n and 22^n choices.
The factor 4^n comes from the published interval theorem. No length
threshold or change of the time scale is needed here.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open Finset HeightIncrements

noncomputable section

variable {k n t d x m : ℕ}

def catalog (n : ℕ) : Finset (Indices n) :=
  lists n (4*n/3) ×ˢ lists n (15*n/2)

theorem catalog_card (n : ℕ) : (catalog n).card ≤ 110^n := by
  unfold catalog
  rw [card_product]
  apply (Nat.mul_le_mul (lists_card _ _) (lists_card _ _)).trans
  have left : (((n+4*n/3).choose n:ℕ):ℝ) ≤ (5:ℝ)^n :=
    choose_rate (u:=3/7) (v:=4/7) (k:=3) (d:=4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have right : (((n+15*n/2).choose n:ℕ):ℝ) ≤ (22:ℝ)^n :=
    choose_rate (u:=2/17) (v:=15/17) (k:=2) (d:=15) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide) (by omega) (by norm_num)
  have h := mul_le_mul left right (Nat.cast_nonneg _) (by positivity)
  rw [← mul_pow,show (5:ℝ)*22 = 110 by norm_num] at h
  exact_mod_cast h

theorem Table.mem (T : Table n d x t) (j : Profile) (fit : Fits (n:=n) (x:=x) (t:=t) j) :
    T.rounded j ∈ catalog n := by
  have mE : Monotone (fun i : Fin n => T.E i) := by
    intro i r le
    rcases le.lt_or_eq with lt|rfl
    · exact (T.strict lt r.isLt).le
    exact le_rfl
  have mO : Monotone (fun i : Fin n => T.O i) :=
    fun _ r le => T.mono le r.isLt
  refine mem_product.mpr ⟨lists_mem ((tick_mono n t (width_pos j)).comp mE) ?_,
    lists_mem ((tick_mono n t (Mode.b_pos (.inl j))).comp mO) ?_⟩
  · intro i
    have cap : (T.E i:ℝ) ≤ t*Mode.evenShare j :=
      le_trans (by exact_mod_cast T.evens i i.isLt) fit.evens
    have le := tick_limit fit.long (width_pos j) n cap
    unfold width at le
    have a : 3*(tick n t (width j) (T.E i):ℝ) ≤ 4*n := by
      unfold width
      exact (mul_le_mul_iff_right₀ (Mode.even_pos j)).mp (by linarith only [le])
    have b : 3*tick n t (width j) (T.E i) ≤ 4*n := by exact_mod_cast a
    change tick n t (width j) (T.E i) ≤ 4*n/3
    omega
  intro i
  have cap : (T.O i:ℝ) ≤ t*Mode.oLim (.inl j) :=
    le_trans (by exact_mod_cast T.odds i i.isLt) fit.odds
  exact Mode.o_bound (.inl j) (tick_limit fit.long (Mode.b_pos (.inl j)) n cap)

def Applicable (G : Grid n) (t : ℕ) : Prop :=
  Valid G ∧ 0 < t ∧ ∃ z : Fin n → ℤ, Nondegenerate z ∧ Small G.first (levels G).weights t z

theorem fixed (input : IntervalInput) (G : Grid n) :
    Covered (Applicable G) (2^76*4^n*n^16) := by
  by_cases ok : Valid G
  · obtain ⟨E,card,hit⟩ := input n ok.dim G.first _ ok.admissible
    refine ⟨E,card,?_⟩
    rintro t ⟨_,pt,z,nz,small⟩
    exact hit t pt z nz small
  exact ⟨∅,by simp,fun _ h => (ok h.1).elim⟩

def Rounded (pn : 0 < n) (j : Profile) (t : ℕ) : Prop :=
  ∃ p ∈ catalog n, Applicable (make pn j p) t

theorem profiled (input : IntervalInput) (pn : 0 < n) (j : Profile) :
    Covered (Rounded pn j) (2^76*440^n*n^16) := by
  have f := Covered.join (P:=fun p => Applicable (make pn j p)) (catalog n)
    (fun p => fixed input _)
  refine f.of_imp ?_ (fun _ h => h)
  refine (Nat.mul_le_mul_right _ (catalog_card n)).trans_eq ?_
  rw [show (440:ℕ) = 110*4 by decide,mul_pow]
  ring

def Active (n t : ℕ) : Prop :=
  ∃ d x, 0 < x ∧ Path n d x t ∧ (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048

theorem dimension (input : IntervalInput) (pn : 0 < n) :
    Covered (Active n) (2^88*440^n*n^16) := by
  have f := Covered.join (P:=Rounded pn) univ (profiled input pn)
  refine f.of_imp ?_ ?_
  · rw [card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)
  rintro t ⟨d,x,px,path,gain⟩
  have pt : 0 < t := by
    by_contra! u
    obtain rfl := Nat.eq_zero_of_le_zero u
    simp only [orbit,Nat.cast_zero] at gain
    linarith only [gain,h_nonneg x]
  obtain ⟨T⟩ := path.expand pn
  obtain ⟨j,fe,fo,c⟩ := Mode.active pt px gain
  have fit : Table.Fits (n:=n) (x:=x) (t:=t) j := ⟨path.many px gain,pt,fe,fo,c⟩
  exact ⟨j,mem_univ _,T.rounded j,T.mem j fit,T.valid j fit,pt,T.Z,T.nondeg,T.small j fit⟩

def scales (m : ℕ) : ℕ := 2^88*m^17*440^m

def cost (m : ℕ) : ℕ := 2^100*m^18*440^m

theorem cost_eq (m : ℕ) : 4096*m*scales m = cost m := by
  unfold cost scales
  ring

def BadScales (m : ℕ) (E : Finset ℕ) : Prop :=
  ∀ ⦃n d x t⦄, n ≤ m → 0 < x → Path n d x t →
    (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048 → Nat.log 2 t ∈ E

theorem exceptional (input : IntervalInput) (m : ℕ) :
    ∃ E : Finset ℕ, E.card ≤ scales m ∧ BadScales m E := by
  have single (i : Fin m) :
      Covered (Active (i.val+1)) (2^88*440^m*m^16) := by
    have le : i.val+1 ≤ m := i.isLt
    refine (dimension input (Nat.succ_pos i.val)).of_imp ?_ (fun _ h => h)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) le)) (Nat.pow_le_pow_left le _)
  obtain ⟨E,card,hit⟩ := Covered.join (P:=fun i : Fin m => Active (i.val+1)) univ single
  refine ⟨E,card.trans_eq ?_,?_⟩
  · rw [card_univ,Fintype.card_fin]
    unfold scales
    ring
  intro n d x t le px path gain
  have hn := path.many px gain
  refine hit t ⟨⟨n-1,by omega⟩,mem_univ _,?_⟩
  change Active (n-1+1) t
  rw [Nat.sub_add_cancel (by omega)]
  exact ⟨d,x,px,path,gain⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
