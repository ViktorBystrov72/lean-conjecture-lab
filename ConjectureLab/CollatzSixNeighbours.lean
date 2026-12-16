module

public import ConjectureLab.CollatzSixMerger

/-!
# Forced clock equality among six consecutive starts

The threshold is eight. The two starts can be chosen at distance one or
two and the meeting is attained within two plus the binary logarithm of
the fourth start. No assumption of convergence is made.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners Delays

variable {x k r q : ℕ}

theorem aligned_four (p : 1 ≤ k) : Joined 3 (8*k+4) (8*k+5) := by
  have a := half (show 8*k+4=2*(4*k+2) by omega)
  have b := half (show 4*k+2=2*(2*k+1) by omega)
  have c := rise (show (2*k+1)%2=1 by omega) (show 3*(2*k+1)+1=2*(3*k+2) by omega)
  have d := rise (show (8*k+5)%2=1 by omega) (show 3*(8*k+5)+1=2*(12*k+8) by omega)
  have e := half (show 12*k+8=2*(6*k+4) by omega)
  have f := half (show 6*k+4=2*(3*k+2) by omega)
  exact Joined.of_paths ((a.join b).join c) ((d.join e).join f) rfl (by omega)

theorem aligned (p : 4 ≤ k) (even : k%2=0) :
    Joined 4 (4*k) (4*k+2) ∨ Joined 4 (4*k+2) (4*k+3) := by
  have a := (half (show 4*k=2*(2*k) by omega)).join (half (show 2*k=2*k by rfl))
  have b := (half (show 4*k+2=2*(2*k+1) by omega)).join
    (rise (by omega) (show 3*(2*k+1)+1=2*(3*k+2) by omega))
  have c := (rise (show (4*k+3)%2=1 by omega) (show 3*(4*k+3)+1=2*(6*k+5) by omega)).join
    (rise (by omega) (show 3*(6*k+5)+1=2*(9*k+8) by omega))
  exact triple (r:=0) p (by simp : k+1=2^0*(k+1)) (by omega) a b c

theorem paths_five (k : ℕ) :
    Path 3 1 (8*k+5) (3*k+2) ∧ Path 3 2 (8*k+6) (3*(3*k+2)+2) ∧
      Path 3 3 (8*k+7) (9*(3*k+2)+8) := by
  have a := rise (show (8*k+5)%2=1 by omega) (show 3*(8*k+5)+1=2*(12*k+8) by omega)
  have b := half (show 12*k+8=2*(6*k+4) by omega)
  have c := half (show 6*k+4=2*(3*k+2) by omega)
  have d := half (show 8*k+6=2*(4*k+3) by omega)
  have e := rise (show (4*k+3)%2=1 by omega) (show 3*(4*k+3)+1=2*(6*k+5) by omega)
  have f := rise (show (6*k+5)%2=1 by omega) (show 3*(6*k+5)+1=2*(3*(3*k+2)+2) by omega)
  have g := rise (show (8*k+7)%2=1 by omega) (show 3*(8*k+7)+1=2*(12*k+11) by omega)
  have h := rise (show (12*k+11)%2=1 by omega) (show 3*(12*k+11)+1=2*(18*k+17) by omega)
  have i := rise (show (18*k+17)%2=1 by omega) (show 3*(18*k+17)+1=2*(9*(3*k+2)+8) by omega)
  exact ⟨(a.join b).join c,(d.join e).join f,(g.join h).join i⟩

theorem residue_five (p : 1 ≤ k) (eq : k+1=2^r*q) (o : q%2=1) :
    Joined (3+r+2) (8*k+5) (8*k+6) ∨ Joined (3+r+2) (8*k+6) (8*k+7) := by
  have u : 3*k+2+1=2^r*(3*q) := by rw [mul_left_comm]; omega
  obtain ⟨a,b,c⟩ := paths_five k
  exact triple (by omega : 4 ≤ 3*k+2) u (by omega) a b c

def Pair (x y z : ℕ) := x ≤ y ∧ y < z ∧ z ≤ x+5 ∧ z ≤ y+2

theorem forced (p : 8 ≤ x) :
    ∃ y z t, Pair x y z ∧ t ≤ 2+(x+3).log2 ∧ Joined t y z := by
  have h : 3 ≤ (x+3).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  by_cases short : x ≤ 12 ∨ x%8=1
  · let j := (x+3)/8
    exact ⟨8*j+4,8*j+5,3,by unfold Pair j; omega,by omega,aligned_four (by unfold j; omega)⟩
  by_cases e : x%4=1
  · let k := x/8
    have a : x=8*k+5 := by unfold k; omega
    obtain ⟨r,q,o,w⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show k+1≠0 by omega) 2 (by decide)
    have l : 3+r ≤ (x+3).log2 := by
      apply (Nat.le_log2 (by omega)).mpr
      have := Nat.le_mul_of_pos_right (2^r) (by omega : 0 < q)
      rw [pow_add]
      omega
    rcases residue_five (by omega : 1 ≤ k) w (by omega) with m|m
    · exact ⟨_,_,_,by unfold Pair; omega,by omega,m⟩
    exact ⟨_,_,_,by unfold Pair; omega,by omega,m⟩
  let k := (x+3)/4
  have a : x ≤ 4*k ∧ 4*k ≤ x+2 ∧ 4 ≤ k := by unfold k; omega
  rcases Nat.mod_two_eq_zero_or_one k with f|f
  · rcases aligned a.2.2 f with m|m
    · exact ⟨_,_,_,by unfold Pair; omega,by omega,m⟩
    exact ⟨_,_,_,by unfold Pair; omega,by omega,m⟩
  exact ⟨_,_,_,by unfold Pair; omega,by omega,aligned_four (by omega : 1 ≤ k/2)⟩

theorem same_clocks (p : 8 ≤ x) :
    ∃ y z, Pair x y z ∧ (∀ i d, Clock y i d ↔ Clock z i d) ∧
      (∀ j, Arrival y j ↔ Arrival z j) ∧ (ReachesOne step y ↔ ReachesOne step z) := by
  obtain ⟨y,z,t,h,_,m⟩ := forced p
  have l : 0 < y := by unfold Pair at h; omega
  have r : 0 < z := l.trans h.2.1
  exact ⟨y,z,h,fun _ _ => m.clocks l r,fun _ => m.arrivals l r,
    reachesOne_of_shortcut_meeting m.1.1.symm,reachesOne_of_shortcut_meeting m.1.1⟩

end ConjectureLab.Collatz.Six
