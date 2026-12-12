module

public import ConjectureLab.CollatzLowBit
import Mathlib.Tactic.Ring

/-!
# A growth gap for the largest synchronized start

A single sufficiently large partner at one prescribed scale forces
convergence to one. Conversely convergence supplies exponentially many
such partners at every sufficiently large scale.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

variable {n y k d s b : ℕ}

theorem grow_lower (n d : ℕ) : 3^d*n ≤ orbit grow d n := by
  induction d generalizing n with
  | zero => simp [orbit]
  | succ d ih =>
    have h : 3*n ≤ grow n := by
      unfold grow
      split
      · omega
      · exact Nat.le_add_right _ _
    rw [orbit,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (ih _)

private theorem not_power (pos : 0 < n) (miss : ¬ReachesOne step n) :
    3 * grow n ≤ 10*n := by
  obtain ⟨i,x,odd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pos.ne' 2 (by decide)
  have ne : x ≠ 1 := by
    rintro rfl
    exact miss ((reaches_iff_grow pos).mpr ⟨0,i,by simp [orbit]⟩)
  have eq : grow (2^i*x) = 2^i*(3*x+1) := by
    have h := grow_scale 1 i x
    change grow _ = 2^i*grow x at h
    rwa [grow_odd (by omega : x%2 = 1)] at h
  rw [eq,mul_left_comm 3,mul_left_comm 10]
  exact Nat.mul_le_mul_left _ (by omega)

theorem slow (pos : 0 < n) (miss : ¬ReachesOne step n) (d : ℕ) :
    3^d * orbit grow d n ≤ 10^d*n := by
  induction d generalizing n with
  | zero => simp [orbit]
  | succ d ih =>
    have h := not_power pos miss
    have next : 0 < grow n := (Nat.mul_pos (by decide) pos).trans_le (grow_lower n 1)
    have fail : ¬ReachesOne step (grow n) := by
      intro reach
      obtain ⟨j,i,e⟩ := (reaches_iff_grow next).mp reach
      exact miss ((reaches_iff_grow pos).mpr ⟨j+1,i,e⟩)
    rw [orbit,pow_succ',mul_assoc,pow_succ 10,mul_assoc]
    exact (Nat.mul_le_mul_left 3 (ih next fail)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h)

theorem grow_powers (i j : ℕ) : orbit grow j (2^i) = 2^(i+2*j) := by
  induction j generalizing i with
  | zero => simp [orbit]
  | succ j ih =>
    have e : grow (2^i) = 2^(i+2) := by
      have h := grow_scale 1 i 1
      rw [mul_one] at h
      rw [pow_add]
      exact h.trans (by rw [orbit,orbit,grow_odd (by decide : 1%2=1)]; rfl)
    rw [orbit,e,ih,show i+2+2*j = i+2*(j+1) by omega]

theorem fast {a i : ℕ} (hit : orbit grow a n = 2^i) (le : a ≤ s) :
    192^s*n ≤ orbit grow (4*s) n := by
  have e : orbit grow s n = 2^(i+2*(s-a)) := by
    rw [← Nat.add_sub_of_le le,grow_add,hit,grow_powers]
    congr 3
    omega
  have mul : orbit grow (4*s) n = (2^6)^s * orbit grow s n := by
    rw [show 4*s = s+3*s by omega,grow_add,e,grow_powers,← pow_mul,← pow_add]
    congr 1
    omega
  rw [mul,show 192 = (2:ℕ)^6*3 by decide,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (grow_lower n s)

/-- A block of four iterations already separates the two possible
exponential rates. The lower test has no unknown constant. -/
theorem reaches_iff_growth (pos : 0 < n) :
    ReachesOne step n ↔ ∃ s : ℕ, 0 < s ∧ 162^s*n ≤ orbit grow (4*s) n := by
  constructor
  · intro reach
    obtain ⟨a,i,h⟩ := (reaches_iff_grow pos).mp reach
    exact ⟨a+1,by omega,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (by decide : 162 ≤ 192) _)).trans (fast h (by omega))⟩
  · rintro ⟨s,hs,h⟩
    by_contra miss
    have le := (Nat.mul_le_mul_left _ h).trans (slow pos miss (4*s))
    rw [pow_mul,pow_mul,← mul_assoc,← mul_pow] at le
    have lt := Nat.pow_lt_pow_left (by decide : 10^4 < 3^4*162) hs.ne'
    exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge le

/-- All the stated witnesses have the same maximal prefix. -/
theorem grow_many (pos : 0 < n) (d : ℕ) (count : b ≤ d)
    (budget : 4*d+2*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S,
      orbit grow d (2^k*n) = orbit grow d y ∧
      y / 2^k = orbit grow d n / 3^d := by
  obtain ⟨t,h⟩ := odd_clock pos d
  subst d
  obtain ⟨S,card,p⟩ := many_top n t 0 count budget
  refine ⟨S,card,fun y hy => ?_⟩
  obtain ⟨_,eq,path⟩ := p y hy
  constructor
  · rw [grow_scale,restore,← path.2,restore k,path.1,zero_add]
  · simpa only [top,zero_add,restore] using eq

theorem grow_upper (eq : orbit grow d (2^k*n) = orbit grow d y) :
    y / 2^k ≤ orbit grow d n / 3^d := by
  rw [grow_scale] at eq
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  rw [eq,Nat.mul_comm (y/2^k),Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans (grow_lower y d)

/-- The exact greatest prefix permits an arbitrary integer threshold. -/
theorem threshold (pos : 0 < n) (budget : 4*d ≤ k) (M : ℕ) :
    (∃ y, orbit grow d (2^k*n) = orbit grow d y ∧ 2^k*M ≤ y) ↔
      3^d*M ≤ orbit grow d n := by
  constructor
  · rintro ⟨y,eq,le⟩
    rw [mul_comm] at le ⊢
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mp
      (((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr le).trans (grow_upper eq))
  · intro le
    obtain ⟨S,card,p⟩ := grow_many pos d (Nat.zero_le d) (by simpa using budget)
    obtain ⟨y,hy⟩ := card_pos.mp (card.symm ▸ Nat.two_pow_pos 0)
    refine ⟨y,(p y hy).1,?_⟩
    rw [mul_comm] at le ⊢
    rw [← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),(p y hy).2]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr le

/-- A statement only about the spread of equal images of the same
iterate of grow. Each witness concerns one finite clock. -/
def Large (s n y : ℕ) : Prop :=
  orbit grow (4*s) (2^(24*s)*n) = orbit grow (4*s) y ∧ 2^(25*s)*n ≤ y

theorem reaches_iff_large (pos : 0 < n) :
    ReachesOne step n ↔ ∃ s : ℕ, 0 < s ∧ ∃ y, Large s n y := by
  rw [reaches_iff_growth pos]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  simp only [Large,show 25*s = 24*s+s by omega,pow_add,mul_assoc]
  rw [threshold pos (by omega : 4*(4*s) ≤ 24*s),pow_mul,← mul_assoc,← mul_pow]
  rfl

/-- Conversely convergence guarantees a large family at every
sufficiently high scale, with no further assumptions. -/
theorem many_large (pos : 0 < n) (reach : ReachesOne step n) :
    ∃ a : ℕ, ∀ s ≥ a, ∃ S : Finset ℕ, S.card = 2^(4*s) ∧ ∀ y ∈ S, Large s n y := by
  obtain ⟨a,i,hit⟩ := (reaches_iff_grow pos).mp reach
  refine ⟨a,fun s hs => ?_⟩
  obtain ⟨S,card,p⟩ := grow_many pos (4*s) (le_refl (4*s))
    (by omega : 4*(4*s)+2*(4*s) ≤ 24*s)
  refine ⟨S,card,fun y hy => ⟨(p y hy).1,?_⟩⟩
  rw [show 25*s = 24*s+s by omega,pow_add,mul_assoc,mul_comm (2^(24*s)),
    ← Nat.le_div_iff_mul_le (Nat.two_pow_pos _),(p y hy).2,
    Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3)),mul_comm _ (3^_),
    pow_mul,← mul_assoc,← mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (by decide : 3^4*2 ≤ 192) _)).trans (fast hit hs)

theorem collatz_iff_large :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ s : ℕ, 0 < s ∧ ∃ y, Large s n y := by
  exact forall_congr' fun _ => forall_congr' fun pos => reaches_iff_large pos

end Partners
end ConjectureLab.Collatz
