module

public import ConjectureLab.CollatzSparseScaleBounds
public import ConjectureLab.CollatzSparseValleyElementary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds in terms of nonempty odd runs only

An initial string of zeros can be removed even when the input word
ends before the next odd state. For a near return we add the same
number of zeros at the other end of the comparison. This leaves the
period parameter and the complete separation test unchanged.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {x y t d u v p r k m n b : ℕ} {N : ℕ → ℕ}

theorem runs_half (x t : ℕ) : runs (2*x) (t+1) = runs x t := by
  have h : shortcut (2*x) = x := by simp [shortcut]
  cases t with
  | zero => simp [runs,ABC.valleys]
  | succ t =>
    simp only [runs,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,ABC.valleys,h]
    split_ifs <;> omega

theorem trim (px : 0 < x) (t : ℕ) :
    ∃ u y v, x = 2^u*y ∧ t=u+v ∧ 0<y ∧ count y v = runs x t ∧
      oddSteps t x = oddSteps v y ∧ orbit shortcut t x = orbit shortcut v y := by
  induction t generalizing x with
  | zero => exact ⟨0,x,0,by simp,rfl,px,rfl,rfl,rfl⟩
  | succ t ih =>
    by_cases e : x%2=0
    · obtain ⟨z,rfl⟩ : ∃ z, x=2*z := ⟨x/2,by omega⟩
      have h : shortcut (2*z) = z := by simp [shortcut]
      obtain ⟨u,y,v,u1,t1,py,c,a,b⟩ := ih (x:=z) (by omega)
      exact ⟨u+1,y,v,by rw [pow_succ',mul_assoc,u1],by omega,py,
        c.trans (runs_half z t).symm,by rw [oddSteps,h,ite_eq_left e,Nat.add_zero,a],
        by rw [orbit,h,b]⟩
    exact ⟨0,x,t+1,by simp,by omega,px,count_odd e _,rfl,rfl⟩

theorem RunBound.runs (f : RunBound k b) (px : 0 < x) (size : x < 2^n)
    (few : Positive.runs x t ≤ k) :
    oddSteps t x+n ≤ 2^b*n ∧ t+n < 2*(2^b*n) ∧
      t+oddSteps t x+2*n < 3*(2^b*n) ∧
      ∀ s ≤ t, orbit shortcut s x < 2^(2^b*n) := by
  obtain ⟨u,y,v,eq,_,py,c,h,_⟩ := trim px t
  obtain ⟨d,path⟩ := Path.of_word y v
  have sy : y < 2^n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos u)).trans_lt
    (eq ▸ size)
  have a := f path py sy (c.le.trans few)
  rw [← h] at a
  have len := shortcut_time px size t
  refine ⟨a,by omega,by omega,?_⟩
  intro s le
  exact (state_strict size s).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_right (oddSteps_mono le x) n).trans a))

namespace Scale

theorem forward_pad (py : 0 < y) (u v : ℕ) :
    forward (2^u*y) (u+v) ≤ 1 + forward y v := by
  let x := 2^u*y
  have px : 0 < x := Nat.mul_pos (Nat.two_pow_pos _) py
  have xy : h y ≤ h x := bits_mono (by positivity : 0 < (y:ℝ)+1)
    (by exact_mod_cast Nat.add_le_add_right (Nat.le_mul_of_pos_left y (Nat.two_pow_pos u)) 1)
  have maxu : (u:ℝ) ≤ h x := by
    rw [← bits_two u]
    exact bits_mono (by positivity) (by exact_mod_cast (show 2^u ≤ x+1 from
      (Nat.le_mul_of_pos_right (2^u) py).trans (Nat.le_succ _)))
  have y1 := zero_lt_one.trans_le (one_le_h py)
  have x1 := zero_lt_one.trans_le (one_le_h px)
  have comp : (1:ℝ)+ (↑(u+v:ℕ):ℝ)/h x ≤ 2^1 * (1+(v:ℝ)/h y) := by
    rw [Nat.cast_add,add_div]
    have a := (div_le_one x1).mpr maxu
    have b := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) v) y1 xy
    linarith only [a,b,show (0:ℝ) ≤ v/h y by positivity]
  have a := bits_mono (by positivity) comp
  rw [bits_product (by positivity) (by positivity),bits_two,Nat.cast_one] at a
  exact a

theorem Cover.run_time (f : Cover N) (pm : 0 < m) (px : 0 < x) (few : runs x t ≤ k) :
    forward x t ≤ 13 + (groupCount k m:ℝ)*rate + 14*N m := by
  obtain ⟨u,y,v,rfl,rfl,py,c,_,_⟩ := trim px t
  linarith only [forward_pad py u v,f.time pm py (c.le.trans few)]

theorem Cover.run_prefix (f : Cover N) (px : 0 < x) (few : runs x t ≤ k) :
    Allowance N k (forward x t) := by
  intro m pm
  linarith only [f.run_time pm px few,growth_lower]

theorem Cover.run_clock (f : Cover N) (c : Delays.Clock x t d) (few : PrefixRuns.count t x ≤ k) :
    Delays.Arrival x (t+d) ∧ Allowance N k (forward x (t+d)) := by
  obtain ⟨u,y,ys,v,rfl,rfl,chain,le⟩ := PrefixRuns.count_iff.mp ⟨c,few⟩
  refine ⟨c.first.2,?_⟩
  intro m pm
  rw [add_assoc u v d]
  linarith only [forward_pad chain.pos u (v+d),f.clock pm chain.clock
    ((chain_count chain).le.trans le),growth_lower]

theorem Cover.run_failed (f : Cover N) (px : 0 < x) (pp : 0 < p)
    (len : t+r=p) (few : runs x t ≤ k)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    Allowance N k (returning p) := by
  obtain ⟨u,y,v,eq,tv,py,c,a,b⟩ := trim px t
  apply f.failed py pp (r:=r+u) (by omega) (c.le.trans few)
  rw [← a,← b]
  unfold Separated
  rw [pow_add,mul_assoc (2^r) (2^u) y,← eq]
  exact fail

theorem Cover.run_record (f : Cover N) (a : Markers.Return p u x t r y) (b : Markers.Record p u)
    (few : runs x t ≤ k) : Allowance N k (returning p) :=
  f.run_failed (record_pos a).1 (record_pos a).2 a.length few (record_failure a b)

end Scale

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
