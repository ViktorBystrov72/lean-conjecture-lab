module

public import ConjectureLab.CollatzDigitOccupancy
public import ConjectureLab.CollatzDigitTransfer
public import ConjectureLab.CollatzDigitPrefix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two individual residue pairs after any lower-set restriction
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real LogTwoThree
open scoped Classical
noncomputable section

variable {N p q d e Z a W b n m P H R : ℕ} {L A : Test}

/-- A positive logarithmic mismatch costs a small factor multiplying
the destination mass. This distinction matters on rare cells. -/
theorem small_ratio (hm : 0 < m) (v : 4*m ≤ n) (u : n*diff P (odds P) ≤ 2*m) :
    (2:ℝ)^P ≤ (1+4*m/n)*3^odds P := by
  have l : 0 < n := by omega
  have w : 4*(m:ℝ) ≤ n := by exact_mod_cast v
  have s : diff P (odds P) ≤ 2*(m:ℝ)/n := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact u
  have low := (odds_spec P).1
  have high : diff P (odds P) ≤ 1/2 := s.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith only [w])
  have e := exp_bound_div_one_sub_of_interval low (by linarith only [high])
  have f : 1/(1-diff P (odds P)) ≤ 1+2*diff P (odds P) := by
    rw [div_le_iff₀ (by linarith only [high])]
    nlinarith only [mul_nonneg low (sub_nonneg.mpr high)]
  have g : exp (diff P (odds P)) ≤ 1+4*m/n := by
    apply (e.trans f).trans
    rw [show 4*(m:ℝ)/n = 2*(2*m/n) by ring]
    linarith only [s]
  have k : diff P (odds P) = log ((2:ℝ)^P/3^odds P) := by
    rw [log_div (by positivity) (by positivity),log_pow,log_pow,diff]
  rwa [k,exp_log (by positivity),div_le_iff₀ (by positivity)] at g

def atom (a b : ℕ) : Test := fun t d => t=a ∧ d=b

private theorem atom_budget (z : Budget (cell (fun _ _ => True) m a b) P R)
    (L : Test) (i j : ℕ) : Budget (select L (atom a b) m i j) P R := by
  intro t d
  obtain ⟨F,w,f⟩ := z (t+i) (d+j)
  refine ⟨F,w,?_⟩
  rintro p v ⟨_,s,u⟩
  apply f p v
  refine ⟨trivial,?_,?_⟩
  · rwa [Nat.add_right_comm]
  rwa [Nat.add_right_comm]

private theorem volume (w : Budget A P R) (hm : 0 < m) (v : 4*m ≤ n)
    (u : n*diff P (odds P) ≤ 2*m) (N : ℕ) :
    freq A N ≤ (1+4*m/n)*freq (shift A P (odds P)) N + 12*R*(edges N).card/(N:ℝ) := by
  let B := shift A P (odds P)
  have e : count A N*(3:ℝ)^odds P ≤
      count B N*2^P + 12*R*(edges N).card*3^odds P := by
    rw [count_starts,count_starts]
    exact_mod_cast copies_transfer w N
  have f := mul_le_mul_of_nonneg_left (small_ratio hm v u) (count_range B N).1
  change count A N/N ≤ (1+4*m/n)*(count B N/N) + _
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3^odds P by positivity)
  linarith only [e,f]

def loss (m H N : ℕ) : ℝ := 144*(H:ℝ)*(edges N).card/(m*N:ℝ)

theorem cell_move (a : 0 < N) (hm : 0 < m) (v : 4*m ≤ n) (h : Accuracy n H)
    (down : Lower L) (r u i j k l : ℕ) :
    freq (select L (atom r u) m i j) N ≤
      (1+4*m/n)*freq (select L (atom r u) m k l) N + loss m H N := by
  obtain ⟨g,s⟩ := difference hm i k
  obtain ⟨e,t⟩ := difference hm j l
  obtain ⟨P,R,x,y,b,c,z⟩ := prescribed hm v h g e
  have w := atom_budget (z (fun _ _ => True) r u) L i j
  apply (volume w hm v b N).trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply freq_mono
    rintro t₀ d₀ ⟨p,q⟩
    have f : (t₀+P+i)%m = (t₀+k)%m := by
      rw [Nat.add_assoc]
      exact (((x.add_right _).trans s).add_left _)
    have o : (d₀+odds P+j)%m = (d₀+l)%m := by
      rw [Nat.add_assoc]
      exact (((y.add_right _).trans t).add_left _)
    exact ⟨down _ _ _ _ p,by rwa [f,o] at q⟩
  have d : (R:ℝ)*m ≤ 12*H := by exact_mod_cast c
  unfold loss
  field_simp
  linarith only [mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) (edges N).card)]

end
end ConjectureLab.Collatz.ClockLaw
