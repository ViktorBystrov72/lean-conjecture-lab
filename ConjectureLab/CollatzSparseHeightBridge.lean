module

public import ConjectureLab.CollatzSparseHeightIntervals
public import ConjectureLab.CollatzSparseHeightRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From Evertse and Ferretti's intervals to bounds for Collatz words

The analytic input is HeightGrid.Intervals. All other steps from a
sequence of translated segments through to the individual and near-return inequalities
are proved from it. The exceptional set works for every positive period
bound l, with a length threshold depending on l.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Finset HeightIncrements

noncomputable section

variable {n K R x k l t r p m g : ℕ}

def Covered (P : ℕ → Prop) (D : ℕ) : Prop :=
  ∃ E : Finset ℕ, E.card ≤ D ∧ ∀ R : ℕ, P R → Nat.log 2 R ∈ E

theorem Covered.of_imp {P Q : ℕ → Prop} {D F : ℕ} (f : Covered P D)
    (le : D ≤ F) (step : ∀ R, Q R → P R) : Covered Q F := by
  obtain ⟨E,c,h⟩ := f
  exact ⟨E,c.trans le,fun R a => h R (step R a)⟩

theorem Covered.join {ι : Type} (S : Finset ι) {P : ι → ℕ → Prop} {D : ℕ}
    (f : ∀ i, Covered (P i) D) :
    Covered (fun R => ∃ i ∈ S, P i R) (S.card * D) := by
  unfold Covered at f
  choose E count hit using f
  refine ⟨S.biUnion E,?_,?_⟩
  · apply card_biUnion_le.trans
    have a := sum_le_sum (s:=S) (fun i _ => count i)
    simpa only [sum_const,smul_eq_mul] using a
  rintro R ⟨i,mem,h⟩
  exact mem_biUnion.mpr ⟨i,mem,hit i R h⟩

def Hit (G : Grid n) (R : ℕ) : Prop :=
  G.Valid ∧ 0 < R ∧ ∃ z : Fin n → ℤ, Nonempty (G.Representation R z)

theorem IntervalInput.grid_cover (input : IntervalInput) (G : Grid n) :
    Covered (Hit G) (2^76 * 4^n * n^16) := by
  by_cases ok : G.Valid
  · obtain ⟨E,card,hit⟩ := Grid.exceptional input ok
    exact ⟨E,card,fun R h => by
      obtain ⟨_,pos,z,⟨w⟩⟩ := h
      exact hit R pos z w⟩
  exact ⟨∅,by simp,fun _ h => (ok h.1).elim⟩

def ByMode (pn : 0 < n) (u : Mode) (R : ℕ) : Prop :=
  ∃ v ∈ Mode.pairs n u, Hit (Mode.grid pn u v) R

theorem IntervalInput.mode_cover (input : IntervalInput) (pn : 0 < n) (u : Mode) :
    Covered (ByMode pn u) (2^76 * 2^(8*n) * n^16) := by
  have all := Covered.join (P:=fun v => Hit (Mode.grid pn u v)) (Mode.pairs n u)
    (fun v => input.grid_cover _)
  refine all.of_imp ?_ (fun _ h => h)
  refine (Nat.mul_le_mul_right _ (Mode.pairs_card u n)).trans_eq ?_
  rw [pow_mul,show (2:ℕ)^8 = 64*4 by decide,mul_pow]
  ring

def Represented (n R : ℕ) : Prop :=
  ∃ K l x t, ∃ w : Packet K l x t n R, ∃ u, w.Fits u

theorem IntervalInput.dimension_cover (input : IntervalInput) (pn : 0 < n) :
    Covered (Represented n) (2^89 * 2^(8*n) * n^16) := by
  have all := Covered.join (P:=ByMode pn) univ (input.mode_cover pn)
  refine all.of_imp ?_ ?_
  · have cnt : (univ : Finset Mode).card ≤ 2^13 := by
      rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
      norm_num
    exact (Nat.mul_le_mul_right _ cnt).trans_eq (by ring)
  rintro R ⟨K,l,x,t,w,u,fit⟩
  exact ⟨u,mem_univ _,w.rounded u,w.rounded_mem u fit,w.valid u fit,w.rpos,
    _,⟨w.representation u fit⟩⟩

theorem IntervalInput.all_dimensions (input : IntervalInput) (K : ℕ) :
    Covered (fun R => ∃ n, 2 ≤ n ∧ n ≤ K+1 ∧ Represented n R)
      (K * (2^89 * 2^(8*(K+1)) * (K+1)^16)) := by
  have single (i : Fin K) :
      Covered (Represented (i.val+2)) (2^89 * 2^(8*(K+1)) * (K+1)^16) := by
    have le : i.val+2 ≤ K+1 := by omega
    apply (input.dimension_cover (show 0 < i.val+2 by omega)).of_imp _ (fun _ h => h)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ le))) (Nat.pow_le_pow_left le _)
  have all := Covered.join (P:=fun i : Fin K => Represented (i.val+2)) univ single
  refine all.of_imp (by rw [card_univ,Fintype.card_fin]) ?_
  rintro R ⟨n,pn,le,rep⟩
  refine ⟨⟨n-2,by omega⟩,mem_univ _,?_⟩
  simpa only [Nat.sub_add_cancel pn] using rep

def enlarge (K : ℕ) (E : Finset ℕ) :=
  (E ×ˢ range (16*K)).image (fun p => p.1+p.2)

theorem enlarge_mem {E : Finset ℕ} (pk : 0 < K) (pr : 0 < R)
    (low : t ≤ 2048*K*R) (up : R ≤ t) (hit : Nat.log 2 R ∈ E) :
    Nat.log 2 t ∈ enlarge K E := by
  have cap : t < 2^(Nat.log 2 R + 16*K) := by
    calc
      _ ≤ 2048*K*R := low
      _ < 2^11 * 2^K * 2^(Nat.log 2 R+1) :=
        Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
          (Nat.lt_pow_succ_log_self (by decide) R) (by positivity)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have lo := Nat.log_mono_right (b:=2) up
  have hi := Nat.log_lt_of_lt_pow (show t ≠ 0 by omega) cap
  exact mem_image.mpr ⟨(Nat.log 2 R,Nat.log 2 t-Nat.log 2 R),
    mem_product.mpr ⟨hit,mem_range.mpr (by omega)⟩,Nat.add_sub_of_le lo⟩

def scaleCount (K : ℕ) := 2^101*(K+1)^18*2^(8*K)

theorem enlarge_card {E : Finset ℕ}
    (old : E.card ≤ K * (2^89 * 2^(8*(K+1)) * (K+1)^16)) :
    (enlarge K E).card ≤ scaleCount K := by
  unfold enlarge
  apply card_image_le.trans
  rw [card_product,card_range]
  apply (Nat.mul_le_mul_right _ old).trans
  have h : K ≤ K+1 := Nat.le_succ K
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_left 16 h)).trans_eq ?_
  unfold scaleCount
  rw [Nat.mul_succ,pow_add]
  generalize K+1 = N
  ring

/-- One finite set suffices for all source heights, all words and all
positive period bounds. No upper bound on its largest index is required. -/
theorem Intervals.exceptional (input : Intervals) (pk : 0 < K) :
    ∃ E : Finset ℕ, E.card ≤ scaleCount K ∧
      ∀ l : ℕ, 0 < l → Exceptional l K (threshold K l) E := by
  obtain ⟨E,card,hit⟩ := input.input.all_dimensions K
  refine ⟨enlarge K E,enlarge_card card,?_⟩
  intro l pl k x t le px blocks long gain
  obtain ⟨n,R,⟨w⟩⟩ := packet_exists pk pl px le long blocks
  obtain ⟨u,fit⟩ := w.fits px gain
  exact enlarge_mem pk w.rpos w.lower w.upper (hit R ⟨n,fit.dimension,w.dim,_,_,_,_,w,u,fit⟩)

def overhead (m : ℕ) := 2^113*m*(m+1)^18*2^(8*m)

theorem overhead_eq (m : ℕ) : 4096*m*scaleCount m = overhead m := by
  unfold scaleCount overhead
  ring

/-- Pointwise estimate, in multiplicative form before taking logarithms. -/
theorem Intervals.description (input : Intervals) (pm : 0 < m) (pl : 0 < l)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (e : Description l k x t) :
    1 + (t:ℝ)/(h x + l) ≤ 2^37 * (m:ℝ)^2 * ((7/4)^g * 2^(overhead m)) := by
  obtain ⟨E,card,f⟩ := input.exceptional pm
  have h := (f l pl).pointwise card pm pl g size px e
  rwa [HeightIncrements.factor,overhead_eq] at h

/-- The effective bound when separation from a dyadic multiple fails. -/
theorem Intervals.translated_near (input : Intervals) (pm : 0 < m) (pl : 0 < l)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    1 + (p:ℝ)/((l:ℝ)+5+16*(Real.log (p:ℝ)/Real.log 2)) ≤
      2^39 * (m:ℝ)^2 * ((7/4)^(g+1) * 2^(overhead m)) := by
  obtain ⟨E,card,f⟩ := input.exceptional pm
  have h := (f l pl).near card pm pl g size px pp len e fail
  rwa [HeightIncrements.factor,overhead_eq] at h

theorem Intervals.pointwise (input : Intervals) (pm : 0 < m) (pl : 0 < l)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (e : Blocks l k x t) (av : ¬Short l x t) :
    1 + (t:ℝ)/(h x + l) ≤ 2^37 * (m:ℝ)^2 * ((7/4)^g * 2^(overhead m)) :=
  input.description pm pl g size px (e.describe av)

theorem no_short_of_failure (pp : 0 < p) (len : t+r=p)
    (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    ¬Short l x t := fun h =>
  allow.elim (fun a => a h) (fun a => fail (h.separated a pp len))

theorem Intervals.near (input : Intervals) (pm : 0 < m) (pl : 0 < l)
    (g : ℕ) (size : k ≤ m*g) (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    1 + (p:ℝ)/((l:ℝ)+5+16*(Real.log (p:ℝ)/Real.log 2)) ≤
      2^39 * (m:ℝ)^2 * ((7/4)^(g+1) * 2^(overhead m)) :=
  input.translated_near pm pl g size px pp len
    (e.describe (no_short_of_failure pp len allow fail)) fail

end
end ConjectureLab.Collatz.Sparse.HeightGrid
