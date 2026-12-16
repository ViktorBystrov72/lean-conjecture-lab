module

public import ConjectureLab.CollatzSparseWindowSlices
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a modular witness back to an actual pair

The test for two initial odd runs is exact. A surviving residue
below the size limit determines a genuine input and its intervening
zero run. No final height check or iteration is required.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

section

variable {x y a b c n m B C W L : ℕ}

theorem Piece.of_divides (div : 2^a ∣ x+1) : Piece x a 0 := by
  induction a with
  | zero => exact .empty
  | succ a ih =>
    have w := ih ((pow_dvd_pow 2 (Nat.le_succ a)).trans div)
    refine .odd w ?_
    obtain ⟨u,eq⟩ := div
    have h := w.formula
    simp only [pow_zero,Nat.add_zero,one_mul] at h
    rw [eq,pow_succ, mul_assoc (2^a),mul_left_comm (3^a)] at h
    have v : orbit shortcut a x+1 = 2*(3^a*u) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
      linarith only [h]
    omega

theorem Piece.of_formula (eq : 2^a*(2^c*y+1)=3^a*(x+1)) :
    Piece x a c ∧ orbit shortcut (a+c) x = y := by
  induction c generalizing y with
  | zero =>
    have div := (((show Nat.Coprime 2 3 by decide).pow_left a).pow_right a).dvd_of_dvd_mul_left
      (show 2^a ∣ 3^a*(x+1) from ⟨_,eq.symm⟩)
    have w := of_divides div
    have p := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (w.formula.trans eq.symm)
    exact ⟨w,by simpa only [pow_zero,one_mul,add_left_inj] using p⟩
  | succ c ih =>
    rw [pow_succ,mul_assoc (2^c)] at eq
    obtain ⟨w,r⟩ := ih eq
    refine ⟨.even w (by omega),?_⟩
    rw [← add_assoc,shortcut_orbit_add,r]
    change shortcut (2*y)=y
    simp [shortcut]

namespace TwoRuns

theorem lift (ab : a ≤ B)
    (v : 3^a*(x+1)+2^a*2^c ≡ 2^a [MOD 2^(B+1+c)]) :
    Piece x a c ∧ 2^(B+1-a) ∣ orbit shortcut (a+c) x+1 := by
  have p : 2^a ≤ 3^a*(x+1) := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨u,h⟩ := (Nat.modEq_iff_exists_eq_add (p.trans (Nat.le_add_right _ _))).mp v.symm
  have pu : 0 < u := by
    by_contra! bad
    obtain rfl := Nat.eq_zero_of_le_zero bad
    rw [mul_zero] at h
    have := Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos c)
    omega
  let y := 2^(B+1-a)*u-1
  have eq : y+1=2^(B+1-a)*u := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) pu)
  have len : B+1+c=a+c+(B+1-a) := by omega
  rw [len,pow_add,pow_add (2:ℕ) a,mul_assoc _ (2^(B+1-a)),← eq] at h
  have first : 2^a*(2^c*y+1)=3^a*(x+1) := by linarith only [h]
  obtain ⟨w,endEq⟩ := Piece.of_formula first
  exact ⟨w,by rw [endEq]; exact ⟨u,eq⟩⟩

end TwoRuns
namespace TwoRuns

theorem restore (ab : a ≤ B) (pw : 0 < W) (wide : 2^(B+1+c) ∣ W)
    (inv : 3*inverse W ≡ 1 [MOD W])
    (eq : residue W B a c=x+1) :
    Piece x a c ∧ 2^(B+1-a) ∣ orbit shortcut (a+c) x+1 := by
  let M := 2^(B+1+c)
  have u : 3^a*coefficient W a ≡ 2^a [MOD M] := by
    have h : coefficient W a ≡ (2*inverse W)^a [MOD M] := (Nat.mod_modEq _ _).of_dvd wide
    have v := h.mul_left (3^a)
    rw [← mul_pow,show 3*(2*inverse W)=2*(3*inverse W) by ring] at v
    exact v.trans (by simpa only [mul_one] using ((inv.of_dvd wide).mul_left 2).pow a)
  have w : x+1 ≡ coefficient W a*(W+1-2^c) [MOD M] := by
    rw [← eq]
    exact Nat.mod_modEq _ _
  have v := w.mul_left (3^a)
  rw [← mul_assoc] at v
  have l := (v.trans (u.mul_right _)).add_right (2^a*2^c)
  have h : 2^c ≤ W := (Nat.pow_le_pow_right (by decide) (show c ≤ B+1+c by omega)).trans
    (Nat.le_of_dvd pw wide)
  rw [← mul_add (2^a) (W+1-2^c),Nat.sub_add_cancel (by omega)] at l
  have r : W+1 ≡ 1 [MOD M] := Nat.add_modEq_right_iff.mpr wide
  exact lift ab (l.trans (by simpa only [mul_one] using r.mul_left (2^a)))

theorem residue_iff (ab : a ≤ B) (pw : 0 < W) (wide : 2^(B+1+c) ∣ W)
    (inv : 3*inverse W ≡ 1 [MOD W])
    (small : x+1 < 2^(B+1+c)) :
    residue W B a c=x+1 ↔
      Piece x a c ∧ ∃ b, B < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1 := by
  constructor
  · intro eq
    obtain ⟨w,d⟩ := restore ab pw wide inv eq
    exact ⟨w,B+1-a,by omega,d⟩
  rintro ⟨w,b,long,d⟩
  exact Nat.mod_eq_of_modEq (congruence w d long pw wide inv).symm small

theorem inverse_ok (n : ℕ) : 3*inverse (2^n) ≡ 1 [MOD 2^n] := by
  have parity : 2^n%3 = 1 ∨ 2^n%3 = 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have v : 3*inverse (2^n) = (if 2^n%3=1 then 2 else 1)*2^n+1 := by
    unfold inverse
    split <;> omega
  rw [v]
  exact Nat.add_modEq_right_iff.mpr (dvd_mul_left _ _)

theorem exact_cell (an : a ≤ n) (nb : n ≤ B) (cc : c ≤ C) :
    let W := 2^(B+1+C)
    L < residue W B a c ∧ residue W B a c ≤ 2^n ↔
      ∃ x, L ≤ x ∧ x < 2^n ∧ Piece x a c ∧ ∃ b,
        B < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1 := by
  let W := 2^(B+1+C)
  have wide : 2^(B+1+c) ∣ W := pow_dvd_pow 2 (by omega)
  have less : 2^n < (2:ℕ)^(B+1+c) := Nat.pow_lt_pow_right (by decide) (by omega)
  have apply_iff (x : ℕ) (size : x < 2^n) := residue_iff (x:=x) (an.trans nb)
    (Nat.two_pow_pos _) wide (inverse_ok _) (lt_of_le_of_lt (Nat.succ_le_of_lt size) less)
  constructor
  · rintro ⟨lo,hi⟩
    let y := residue W B a c - 1
    have eq : residue W B a c=y+1 := (Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) lo)).symm
    have l : L ≤ y := by unfold y W; omega
    have s : y < 2^n := by unfold y W; omega
    exact ⟨y,l,s,(apply_iff _ s).mp eq⟩
  rintro ⟨x,l,s,h⟩
  rw [(apply_iff x s).mpr h]
  omega

end TwoRuns

namespace TwoRuns

def Uniform (L n B : ℕ) : Prop :=
  ∀ ⦃x a c b : ℕ⦄, L ≤ x → x < 2^n → Piece x a c → 0 < c →
    2^b ∣ orbit shortcut (a+c) x+1 → a+b ≤ B

theorem dimensions (px : 0 < x) (size : x < 2^n) (w : Piece x a c)
    (d : 2^b ∣ orbit shortcut (a+c) x+1) :
    a ≤ n ∧ c ≤ 2*n ∧ a+b ≤ 3*n := by
  have av := (w.controls px).1.trans (height_le size)
  have an : a ≤ n := by exact_mod_cast av
  have tt := shortcut_time px size (a+c)
  have u := Nat.le_of_dvd (Nat.succ_pos _) d
  have v := state_strict size (a+c)
  have r := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (u.trans (Nat.succ_le_of_lt v))
  rw [w.odds] at r tt
  omega

theorem check_iff (low : 0 < L) (nb : n ≤ B) :
    check n 0 (2*n) L B=true ↔ Uniform L n B := by
  unfold check
  dsimp only
  rw [Bool.and_eq_true,decide_eq_true_eq]
  have inv := inverse_ok (B+1+2*n)
  constructor
  · intro pass x a c b le size w zeros d
    obtain ⟨an,cc,_⟩ := dimensions (low.trans_le le) size w d
    by_contra! long
    have cell := (exact_cell an nb cc).mpr ⟨x,le,size,w,b,long,d⟩
    have row := through_ok (n:=n+1) (j:=a) pass.2 (by omega)
    have v := through_ok (n:=2*n) (j:=c-1) row (by omega)
    rw [Nat.sub_add_cancel zeros,decide_eq_true_eq] at v
    omega
  intro h
  refine ⟨⟨nb,by omega,inv⟩,?_⟩
  rw [through_iff]
  intro a an
  rw [through_iff]
  intro i lt
  rw [decide_eq_true_eq]
  by_contra! bad
  obtain ⟨x,le,size,w,b,long,d⟩ := (exact_cell (Nat.lt_succ_iff.mp an) nb
    (Nat.succ_le_of_lt lt)).mp bad
  exact long.not_ge (h le size w (Nat.succ_pos i) d)

theorem guaranteed (low : 0 < L) (n : ℕ) : check n 0 (2*n) L (3*n)=true := by
  apply (check_iff low (by omega)).mpr
  intro x a c b le size w _ d
  exact (dimensions (low.trans_le le) size w d).2.2

end TwoRuns

namespace TwoRuns

def cut (L n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | s+1, lo, hi =>
      let mid := (lo+hi)/2
      if check n 0 (2*n) L mid then cut L n s lo mid
      else cut L n s (mid+1) hi

theorem Uniform.weaken {D : ℕ} (e : Uniform L n B) (le : B ≤ D) : Uniform L n D := by
  intro x a c b l size w pos h
  exact (e l size w pos h).trans le

theorem cut_spec {lo hi s : ℕ} (low : 0 < L) (start : n ≤ lo)
    (le : lo ≤ hi) (width : hi+1 ≤ lo+2^s) (valid : Uniform L n hi) :
    lo ≤ cut L n s lo hi ∧ cut L n s lo hi ≤ hi ∧
    Uniform L n (cut L n s lo hi) ∧
    ∀ D, lo ≤ D → Uniform L n D → cut L n s lo hi ≤ D := by
  induction s generalizing lo hi with
  | zero =>
    rw [pow_zero] at width
    exact ⟨le,le_rfl,valid,fun _ l _ => by rw [cut]; omega⟩
  | succ s ih =>
    rw [pow_succ] at width
    rw [cut]
    split
    next yes =>
      obtain ⟨l,h,a,b⟩ := ih start (show lo ≤ (lo+hi)/2 by omega) (by omega)
        ((check_iff low (by omega)).mp yes)
      exact ⟨l,h.trans (by omega),a,b⟩
    next no =>
      have bad : ¬Uniform L n ((lo+hi)/2) := fun h => no ((check_iff low (by omega)).mpr h)
      have step : (lo+hi)/2+1 ≤ hi := by
        by_contra! v
        exact bad (valid.weaken (by omega))
      obtain ⟨l,h,a,b⟩ := ih (by omega) step (by omega) valid
      refine ⟨le_trans (by omega) l,h,a,?_⟩
      intro D _ e
      exact b D (by by_contra! v; exact bad (e.weaken (by omega))) e

/-- The smallest uniform upper bound constrained to be at least n. -/
def best (L n : ℕ) := cut L n (Nat.clog 2 (2*n+1)) n (3*n)

theorem best_spec (low : 0 < L) (n : ℕ) :
    n ≤ best L n ∧ best L n ≤ 3*n ∧ Uniform L n (best L n) ∧
    ∀ D, n ≤ D → Uniform L n D → best L n ≤ D := by
  exact cut_spec low le_rfl (by omega) (by have := Nat.le_pow_clog (by decide : 1<2) (2*n+1); omega)
    ((check_iff low (by omega)).mp (guaranteed low n))

theorem best_le_iff (low : 0 < L) (nb : n ≤ B) :
    best L n ≤ B ↔ Uniform L n B := by
  obtain ⟨_,_,v,opt⟩ := best_spec low n
  exact ⟨v.weaken,opt _ nb⟩

end TwoRuns

namespace TwoRuns

theorem best_gt (low : 0 < L) (range : L < 2^n) : n < best L n := by
  have pos : 0 < n := by
    by_contra! bad
    obtain rfl := Nat.eq_zero_of_le_zero bad
    simp only [pow_zero] at range
    omega
  have high : 1 < (3:ℕ)^n := Nat.one_lt_pow pos.ne' (by decide)
  obtain ⟨c,y,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 3^n-1≠0 by omega) 2 (by decide)
  have cp : 0 < c := by
    have o : 3^n%2=1 := by
      rw [Nat.pow_mod]
      simp
    by_contra! bad
    obtain rfl := Nat.eq_zero_of_le_zero bad
    rw [pow_zero,one_mul] at eq
    omega
  have form : 2^n*(2^c*y+1)=3^n*(2^n-1+1) := by
    rw [show 2^c*y+1=3^n by omega,Nat.sub_add_cancel (Nat.two_pow_pos _),mul_comm]
  obtain ⟨w,endEq⟩ := Piece.of_formula form
  have valid : Uniform L n (best L n) := (best_spec low n).2.2.1
  have e := valid (x:=2^n-1) (b:=1)
    (by omega) (by omega) w cp (by rw [endEq,pow_one]; omega)
  exact e

theorem attains (low : 0 < L) (range : L < 2^n) :
    ∃ x a c b, L ≤ x ∧ x < 2^n ∧ Piece x a c ∧ 0 < a ∧ 0 < c ∧ 0 < b ∧
      2^b ∣ orbit shortcut (a+c) x+1 ∧
      ¬ 2^(b+1) ∣ orbit shortcut (a+c) x+1 ∧ a+b=best L n := by
  have gt := best_gt low range
  have bad : ¬ Uniform L n (best L n-1) := fun e =>
    (show best L n-1 < best L n by omega).not_ge ((best_spec low n).2.2.2 _ (by omega) e)
  unfold Uniform at bad
  push Not at bad
  obtain ⟨x,a,c,b,l,s,w,cp,d,h⟩ := bad
  have e := (best_spec low n).2.2.1
  have v := e l s w cp d
  have an := (dimensions (low.trans_le l) s w d).1
  have st := state_strict s (a+c)
  rw [w.odds] at st
  have bn := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (Nat.succ_pos _) d).trans (Nat.succ_le_of_lt st))
  exact ⟨x,a,c,b,l,s,w,by omega,cp,by omega,d,fun d' => by have := e l s w cp d'; omega,by omega⟩

end TwoRuns

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
