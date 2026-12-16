module

public import ConjectureLab.CollatzOctaveTrim
public import ConjectureLab.CollatzHeightCeiling
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Total occupation of a simple lap

The window estimate also applies to a set of starts in an infinite
run provided each fixed shift of those starts has distinct inputs.
Periodicity is used only for summing the cyclic windows.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

variable {m M i j k n w u x t : ℕ} {Y T : ℕ → ℕ}

theorem windows (A : Finset ℕ) (r : Run Y T)
    (v : ∀ k, m ≤ orbit step k (Y 0)) (p : 2^71 ≤ m) (q : m ≤ M)
    (z : u ≤ w) (s : w ≤ 94) (a : ∀ j < u, Set.InjOn (fun i => Y (i+j)) A) :
    u*A.card ≤ (∑ i ∈ A, tally m Y i w) + budget M w u := by
  have d := sum_le_sum (s:=A) (fun i _ => pay z m Y i)
  rw [sum_const,smul_eq_mul,Nat.mul_comm A.card,sum_add_distrib,
    sum_comm (s:=A) (t:=range u)] at d
  refine d.trans (Nat.add_le_add_left ?_ _)
  apply sum_le_sum
  intro b hb
  have t := mem_range.mp hb
  rw [sum_comm]
  have f := sum_le_sum (s:=range (b+1)) (fun j hj => bill_bound (w:=w-b) (j:=j)
    A r v p q (by omega) (by omega) (a j (by have := mem_range.mp hj; omega)) (u-b))
  rwa [sum_const,card_range,smul_eq_mul] at f

theorem period_inj (x₀ : 0 < n) (f : Function.Periodic Y n)
    (v : Set.InjOn Y (range n)) (j : ℕ) : Set.InjOn (fun i => Y (i+j)) (range n) := by
  have red (i : ℕ) : Y i = Y (i%n) := by
    have d := f.nat_mul (i/n) (i%n)
    simpa only [Nat.cast_id,Nat.mul_comm (i/n) n,Nat.mod_add_div] using d
  intro a ha b hb p
  have h : a+j ≡ b+j [MOD n] := v (mem_range.mpr (Nat.mod_lt _ x₀))
    (mem_range.mpr (Nat.mod_lt _ x₀)) ((red (a+j)).symm.trans (p.trans (red (b+j))))
  exact (h.add_right_cancel' j).eq_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb)

theorem sum_tally (f : Function.Periodic Y n) (m w : ℕ) :
    ∑ i ∈ range n, tally m Y i w = w*count m Y n := by
  have g (j : ℕ) : ∑ i ∈ range n, flag m (Y (i+j)) = count m Y n := by
    have d : ∑ i ∈ range (n+j), flag m (Y i) =
        ∑ i ∈ range (j+n), flag m (Y i) := by rw [Nat.add_comm n j]
    rw [sum_range_add,sum_range_add] at d
    have tj (i : ℕ) : Y (i+n) = Y i := f i
    simp only [Nat.add_comm n,tj,Nat.add_comm j] at d
    unfold count
    omega
  unfold tally
  simp only [count]
  rw [sum_comm]
  change (∑ j ∈ range w, ∑ i ∈ range n, flag m (Y (i+j))) = w*count m Y n
  simp only [g,sum_const,card_range,smul_eq_mul]

theorem cyclic (r : Run Y T)
    (v : ∀ k, m ≤ orbit step k (Y 0)) (p : 2^71 ≤ m) (q : m ≤ M)
    (z : u ≤ w) (s : w ≤ 94) (x₀ : 0 < n)
    (f : Function.Periodic Y n) (a : Set.InjOn Y (range n)) :
    u*n ≤ w*count m Y n + budget M w u := by
  have d := windows (range n) r v p q z s (fun j _ => period_inj x₀ f a j)
  rwa [card_range,sum_tally f] at d

theorem odd_period (r : Run Y T) (h : Y 0 = orbit step i x)
    (c : counts k x = (t,n)) (e : orbit step k x = x) :
    Function.Periodic Y n := by
  have g : orbit step k (Y 0) = Y 0 := by
    rw [h,← travel,Nat.add_comm i k,travel,e]
  have d : (counts k (Y 0)).2 = n := by
    have v : (counts (i+k) x).2 = (counts (k+i) x).2 := by rw [Nat.add_comm i k]
    rw [counts_join,counts_join k i,c,e,← h] at v
    simp only at v
    omega
  intro j
  have z : orbit step (k+(T j+j)) (Y 0) = Y j := by
    rw [travel,g,(r.follow j).1]
  have t₀ : T (j+n)+(j+n) = k+(T j+j) := by
    apply odd_count_injective (x:=Y 0) (by rw [(r.follow (j+n)).1,r.odd]) (by rw [z,r.odd])
    rw [(r.follow (j+n)).2,counts_join,g,(r.follow j).2,d]
    simp [Nat.add_comm]
  rw [← (r.follow (j+n)).1,t₀,z]

end ConjectureLab.Collatz.Returns.Octave
