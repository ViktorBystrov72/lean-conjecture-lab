module

public import ConjectureLab.CollatzHeightWeights
public import ConjectureLab.CollatzHeightWindows
public import ConjectureLab.CollatzHeightPopulation
import Mathlib.Tactic.Linarith

/-!
# A population bound from the dyadic levels of an entire lap

A lap may start at an even value. Rotate to its first odd input, identify
the successive odd inputs using their counts and charge the same list
both for its rank distribution and for its distinct windows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Finset Periods

variable {x H M k t d i j : ℕ}

private theorem odd_count_lt (l : i < j) (o : orbit step i x % 2 = 1) :
    (counts i x).2 < (counts j x).2 := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_lt l
  rw [Nat.add_assoc,counts_join]
  simp [counts,o]

theorem odd_count_injective (a : orbit step i x % 2 = 1)
    (b : orbit step j x % 2 = 1) (e : (counts i x).2 = (counts j x).2) : i = j := by
  rcases lt_trichotomy i j with f|f|f
  · exact ((odd_count_lt f a).ne e).elim
  · exact f
  exact ((odd_count_lt f b).ne e.symm).elim

/-- Odd inputs in chronological order on any simple segment. -/
theorem High.simple_inputs (h : High H x k) (pos : 0 < H) (c : counts k x = (t,d))
    (p : 0 < d) (simple : Set.InjOn (fun i => orbit step i x) (range k)) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ Set.InjOn Y (range d) ∧
      (∀ i < d, ∃ j < k, Y i = orbit step j x) ∧
      Real.log (orbit step k x) - Real.log x + gap t d = ∑ i ∈ range d, charge (Y i) := by
  obtain ⟨Z,f,a⟩ := h.inputs pos c
  obtain ⟨j₀,l₀,s₀,c₀,z₀,o₀⟩ := f 0 p
  obtain ⟨Y,T,r,y⟩ := run_exists o₀
  have loc (i : ℕ) (l : i < d) : ∃ j < k, (counts j x).2 = i ∧
      Y i = orbit step j x ∧ Z i = Y i := by
    obtain ⟨j,v,s,g,z,o⟩ := f i l
    have b : orbit step (j₀+(T i+i)) x = Y i := by
      rw [travel,← z₀,← y,(r.follow i).1]
    have m : j₀+(T i+i) = j := by
      apply odd_count_injective (by rw [b,r.odd]) (by rw [← z,o])
      rw [counts_join,c₀,← z₀,← y,(r.follow i).2,g]
      simp
    rw [m] at b
    exact ⟨j,v,by rw [g],b.symm,z.trans b⟩
  have inj : Set.InjOn Y (range d) := by
    intro i u j v q
    obtain ⟨s,l,b,y₁,_⟩ := loc i (mem_range.mp u)
    obtain ⟨t,w,g,y₂,_⟩ := loc j (mem_range.mp v)
    have eq : s = t := simple (mem_range.mpr l) (mem_range.mpr w) (y₁.symm.trans (q.trans y₂))
    rw [← b,← g,eq]
  refine ⟨Y,T,r,inj,fun i l => ?_,a.trans (sum_congr rfl fun i u => ?_)⟩
  · obtain ⟨j,v,_,b,_⟩ := loc i l
    exact ⟨j,v,b⟩
  obtain ⟨_,_,_,_,b⟩ := loc i (mem_range.mp u)
  rw [b]

/-- Enumerate a complete simple lap in the odd clock, starting at
its first odd input. The final count bound holds for every ceiling. -/
theorem High.odd_lap (h : High H x k) (pos : 0 < H) (c : counts k x = (t,d))
    (p : 0 < d) (e : orbit step k x = x)
    (simple : Set.InjOn (fun i => orbit step i x) (range k)) :
    ∃ Y T : ℕ → ℕ, Run Y T ∧ (∀ i, H ≤ orbit step i (Y 0)) ∧ Set.InjOn Y (range d) ∧
      gap t d = ∑ i ∈ range d, charge (Y i) ∧
      ∀ M, (exceed M Y d).card ≤ (largeOdds M x k).card := by
  obtain ⟨Y,T,r,inj,loc,a⟩ := h.simple_inputs pos c p simple
  rw [e,sub_self,zero_add] at a
  obtain ⟨j₀,l₀,y⟩ := loc 0 p
  refine ⟨Y,T,r,fun i => ?_,inj,a,fun M => ?_⟩
  · rw [y,← travel]
    obtain ⟨j,l,b⟩ := lap_reduce (by omega) e (j₀+i)
    exact b ▸ h j l.le
  apply card_le_card_of_injOn Y _ (inj.mono (filter_subset _ _))
  intro i u
  obtain ⟨v,q⟩ := mem_filter.mp u
  obtain ⟨j,l,b⟩ := loc i (mem_range.mp v)
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr l,by rw [← b]; exact ⟨r.odd i,q⟩⟩,b.symm⟩

theorem High.level_population {A B C : ℝ} {u S : ℕ}
    (h : High (2^71) x 355504839929) (e : orbit step 355504839929 x = x)
    (p : 0 < M) (z : M ≤ 4*3^47) (w : TierWeight A B C) (q : C ≤ 199/100)
    (s : 48*(48+u).choose 49 = S) :
    (137528045312-665)*A + C*(u*(137528045312-47)-(S:ℝ))/48 ≤
      3*M*gap 217976794617 137528045312 + (B+C*u)*(largeOdds M x 355504839929).card := by
  obtain ⟨Y,T,r,b,v,g,c⟩ := h.odd_lap (by decide) (h.long_counts e) (by decide) e (h.simple_lap e)
  have a := r.tier_estimate b p w q 137528045312
  rw [← g] at a
  have f := r.level_windows b (by decide : 0 < 48) (by decide) z v u
  rw [s] at f
  have l : (u:ℝ)*(137528045312-47) ≤
      S + 48*(tierSum M Y 137528045312:ℝ) + u*48*(exceed M Y 137528045312).card := by
    rw [show (137528045312:ℝ)-47 = ↑(137528045312+1-48 : ℕ) by norm_num]
    exact_mod_cast f
  have j : ((exceed M Y 137528045312).card:ℝ) ≤ (largeOdds M x 355504839929).card :=
    Nat.cast_le.mpr (c M)
  have m := add_nonneg w.2.1 (mul_nonneg w.2.2.1 (Nat.cast_nonneg (α:=ℝ) u))
  push_cast at a
  linarith only [a,mul_le_mul_of_nonneg_left l w.2.2.1,mul_le_mul_of_nonneg_left j m]

private theorem budget_nine : 48*(48+9).choose 49 = 79315750800 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

private theorem budget_eight : 48*(48+8).choose 49 = 11132035200 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide

/-- A uniform inequality for thresholds up to 45 times the high floor. -/
theorem High.ceiling_bound {m : ℕ} (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (p : 0 < m) (z : m ≤ 45) :
    (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(9*(137528045312-47)-79315750800)/48 ≤
      (m:ℝ)*6365666469 + (2+9*112/100)*(largeOdds (m*2^71) x 355504839929).card := by
  have s : m*2^71 ≤ 4*3^47 :=
    (Nat.mul_le_mul_right _ z).trans (by decide)
  have a := h.level_population e (Nat.mul_pos p (by decide : 0 < 2^71)) s
    calibrated_weight (by norm_num) budget_nine
  have g := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
  push_cast at a g
  linarith only [a,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m)]

private theorem ceiling_count {m R : ℕ} (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) (p : 0 < m) (z : m ≤ 45)
    (q : (m:ℝ)*6365666469 + (2+9*112/100)*(R:ℝ) <
      (137528045312-665)*(142948/100000:ℝ) +
        (112/100)*(9*(137528045312-47)-79315750800)/48) :
    R+1 ≤ (largeOdds (m*2^71) x 355504839929).card := by
  have a := q.trans_le (h.ceiling_bound e p z)
  by_contra! s
  have b : ((largeOdds (m*2^71) x 355504839929).card:ℝ) ≤ R :=
    Nat.cast_le.mpr (Nat.le_of_lt_succ s)
  exact a.not_ge (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by norm_num)))

theorem High.folded_population (h : High (2^71) x 355504839929)
    (e : orbit step 355504839929 x = x) :
    2339016995 ≤ (largeOdds (31*2^71) x 355504839929).card ∧
    1122250368 ≤ (largeOdds (33*2^71) x 355504839929).card ∧
    595291223 ≤ (largeOdds (34*2^71) x 355504839929).card ∧
    68332078 ≤ (largeOdds (35*2^71) x 355504839929).card := by
  refine ⟨?_,ceiling_count (m:=33) (R:=1122250367) h e (by decide) (by decide) (by norm_num),
    ceiling_count (m:=34) (R:=595291222) h e (by decide) (by decide) (by norm_num),
    ceiling_count (m:=35) (R:=68332077) h e (by decide) (by decide) (by norm_num)⟩
  have a := h.level_population e (by decide : 0 < 31*2^71) (by decide)
    basic_tier_weight (by norm_num) budget_eight
  have g := (cost_box (t:=217976794617) (d:=137528045312) (i:=2) (j:=1) rfl rfl).2
  by_contra! s
  have u : ((largeOdds (31*2^71) x 355504839929).card:ℝ) ≤ 2339016994 :=
    by exact_mod_cast Nat.le_of_lt_succ s
  change ((largeOdds 73196680484479500812288 x 355504839929).card:ℝ) ≤ 2339016994 at u
  push_cast at a g
  norm_num at g
  linarith only [a,g,u]

end ConjectureLab.Collatz.Returns
