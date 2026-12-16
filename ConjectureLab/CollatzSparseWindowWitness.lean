module

public import ConjectureLab.CollatzSparseWindowMatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A two-run maximizer from the string comparison table

The table returns a source and both run lengths as well as the
intervening zero length. Each pair of indices is evaluated at
one precision, independent of the maximum being sought.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

section

variable {n a b c x y L B k N U V E : ℕ}

def winner (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
      let i := winner f r
      if f i < f (r+1) then r+1 else i

theorem winner_spec (f : ℕ → ℕ) (r : ℕ) :
    winner f r ≤ r ∧ ∀ i ≤ r, f i ≤ f (winner f r) := by
  induction r with
  | zero => exact ⟨le_rfl,fun i le => by rw [Nat.eq_zero_of_le_zero le,winner]⟩
  | succ r ih =>
    rw [winner]
    split
    next yes =>
      refine ⟨le_rfl,fun i le => ?_⟩
      rcases le.eq_or_lt with rfl|lt
      · exact le_rfl
      exact (ih.2 _ (by omega)).trans yes.le
    next no =>
      refine ⟨ih.1.trans (Nat.le_succ _),fun i le => ?_⟩
      rcases le.eq_or_lt with rfl|lt
      · exact le_of_not_gt no
      exact ih.2 _ (by omega)

def bestGap (L n a : ℕ) :=
  winner (fun i => score L n a (i+1)) (2*n-1)+1

def column (L n a : ℕ) := score L n a (bestGap L n a)

def bestStart (L n : ℕ) := winner (column L n) n

def optimum (L n : ℕ) := column L n (bestStart L n)

theorem at_most (an : a ≤ n) (cp : 0 < c) (cc : c ≤ 2*n) :
    score L n a c ≤ optimum L n := by
  have v := (winner_spec (fun i => score L n a (i+1)) (2*n-1)).2 (c-1) (by omega)
  rw [Nat.sub_add_cancel cp] at v
  exact v.trans ((winner_spec (column L n) n).2 a an)

theorem bestStart_le (L n : ℕ) : bestStart L n ≤ n :=
  (winner_spec _ _).1

theorem bestGap_range (L a : ℕ) (pos : 0 < n) :
    0 < bestGap L n a ∧ bestGap L n a ≤ 2*n := by
  have := (winner_spec (fun i => score L n a (i+1)) (2*n-1)).1
  unfold bestGap
  omega

theorem optimum_eq (low : 0 < L) (range : L < 2^n) : optimum L n = best L n := by
  obtain ⟨x,a,c,b,le,size,w,_,cp,_,d,full,eq⟩ := attains low range
  have gt := best_gt low range
  obtain ⟨an,cc,cap⟩ := dimensions (low.trans_le le) size w d
  have pos : 0 < n := by omega
  apply le_antisymm
  · by_contra! bad
    obtain ⟨y,ly,sy,v,i,large,p⟩ :=
      (score_iff (bestStart_le L n) (bestGap_range L (bestStart L n) pos).2 gt.le
        (best_spec low n).2.1).mp bad
    exact large.not_ge ((best_spec low n).2.2.1 ly sy v (bestGap_range L _ pos).1 p)
  obtain ⟨id,val⟩ := exact_value (low.trans_le le) size w d full (by omega)
  have high := at_most (L:=L) an cp cc
  rwa [score,ite_eq_left (by omega),val,eq] at high

theorem power_limit (size : x < 2^n) (w : Piece x a c)
    (d : 2^b ∣ orbit shortcut (a+c) x+1) (an : a ≤ n) (long : n+k < a+b) :
    2^(k+c) < 3^a := by
  let y := orbit shortcut (a+c) x
  have le : 2^b ≤ y+1 := Nat.le_of_dvd (Nat.succ_pos _) d
  have u : 2^(n+k+1+c) ≤ 2^a*2^c*(y+1) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show n+k+1+c ≤ a+c+b by omega)).trans
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ le
  have t := Nat.mul_le_mul_right (2^c) (Nat.pow_le_pow_right (by decide : 0 < 2) an)
  have h := Nat.mul_le_mul_left (3^a) (show x+1 ≤ 2^n from size)
  have f : 2^a*(2^c*y+1)=3^a*(x+1) := w.formula
  have v : 2^n*2^c ≤ 2^n*2^(k+c) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show n+k+1+c=n+(k+c)+1 by omega,pow_succ,pow_add 2 n] at u
  apply Nat.lt_of_mul_lt_mul_left (a:=2^n)
  linarith only [u,t,h,f,v,Nat.two_pow_pos a]

theorem triangle (size : x < 2^n) (w : Piece x a c)
    (d : 2^b ∣ orbit shortcut (a+c) x+1) (an : a ≤ n) (long : n+k < a+b) :
    k+c < 2*a := by
  have h := power_limit size w d an long
  have v : 3^a ≤ (2:ℕ)^(2*a) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_le v)

theorem hit (low : 0 < L) (an : a ≤ n) (cp : 0 < c) (cc : c ≤ 2*n)
    (above : n < score L n a c) :
    let z := candidate n a c
    let b := score L n a c-a
    L ≤ z ∧ z < 2^n ∧ 0 < a ∧ 0 < b ∧ Piece z a c ∧
      2^b ∣ orbit shortcut (a+c) z+1 ∧ ¬2^(b+1) ∣ orbit shortcut (a+c) z+1 := by
  have cap := score_le low an cc
  have ok : L ≤ candidate n a c := by
    by_contra! bad
    rw [score,ite_eq_right bad.not_ge] at above
    omega
  have eq : score L n a c = value n a c := ite_eq_left ok
  have size := candidate_lt n a c
  obtain ⟨w,b,h,d⟩ := (value_iff an cc (B:=score L n a c-1) (by omega)
    (by omega) size).mp ⟨rfl,by omega⟩
  have v : ∀ i, 2^i ∣ orbit shortcut (a+c) (candidate n a c)+1 →
      a+i ≤ score L n a c := by
    intro i p
    by_contra! high
    have z := (value_iff an cc above.le cap size).mpr ⟨w,i,high,p⟩
    omega
  have ap := triangle size w d an (k:=0) (by omega)
  have hb := v b d
  refine ⟨ok,size,by omega,by omega,w,?_,?_⟩
  · exact (pow_dvd_pow 2 (show score L n a c-a ≤ b by omega)).trans d
  intro e
  have u := v _ e
  omega

theorem witness (low : 0 < L) (range : L < 2^n) :
    let a := bestStart L n
    let c := bestGap L n a
    let z := candidate n a c
    let b := optimum L n-a
    L ≤ z ∧ z < 2^n ∧ 0 < a ∧ 0 < c ∧ 0 < b ∧ Piece z a c ∧
      2^b ∣ orbit shortcut (a+c) z+1 ∧ ¬2^(b+1) ∣ orbit shortcut (a+c) z+1 ∧
      a+b=best L n := by
  have pos : 0 < n := by
    by_contra! bad
    obtain rfl := Nat.eq_zero_of_le_zero bad
    simp only [pow_zero] at range
    omega
  have high : n < optimum L n := (optimum_eq low range).symm ▸ best_gt low range
  have an := bestStart_le L n
  obtain ⟨cp,cc⟩ := bestGap_range L (bestStart L n) pos
  obtain ⟨lo,hi,ap,bp,w,d,no⟩ := hit low an cp cc high
  refine ⟨lo,hi,ap,cp,bp,w,d,no,?_⟩
  rw [Nat.add_sub_of_le (an.trans high.le),optimum_eq low range]

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
