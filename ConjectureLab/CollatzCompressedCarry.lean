module

public import ConjectureLab.CollatzCompressedLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The carry invariant for a binary numerator divided by an odd number

The incoming carry r, unread numerator A and number a of earlier odd
inputs describe the actual state y. A Link succeeds exactly when
all the corresponding shortcut inputs are even.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Compressed

open Partners

variable {B M a s w r u A V x y : ℕ}

abbrev weight (B M a : ℕ) := 3^(M-a)*B
abbrev shift (B M : ℕ) := 3^M*B

structure Frame (B M a A r y : ℕ) : Prop where
  cap : a ≤ M
  room : r < 3*shift B M
  eq : r + 3^M*A = weight B M a*y + shift B M

theorem initial (b : 0 < B) (M A : ℕ) :
    Frame B M 0 A (3^M*(B-A%B)) (A/B) := by
  have k := Nat.mod_lt A b
  have h := Nat.mul_le_mul_left (3^M) (Nat.sub_le B (A%B))
  constructor
  · exact Nat.zero_le _
  · have := Nat.mul_pos (show 0 < (3:ℕ)^M by positivity) b
    unfold shift
    omega
  simp only [weight,shift,Nat.sub_zero,mul_assoc,← mul_add]
  congr 1
  have := Nat.div_add_mod A B
  omega

theorem Frame.unique (b : 0 < B) (p : Frame B M a A r x) (q : Frame B M a A r y) :
    x=y := by
  have t := Nat.add_right_cancel (p.eq.symm.trans q.eq)
  exact Nat.eq_of_mul_eq_mul_left (show 0 < weight B M a by unfold weight; positivity) t

private theorem cut_eq (p : Frame B M a (w+2^s*V) r y) :
    r + 3^M*w + (2^s-1)*shift B M + 2^s*(3^M*V) =
      weight B M a*y + 2^s*shift B M := by
  have v : (2^s-1)*shift B M+shift B M=2^s*shift B M := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.two_pow_pos s)]
  have h := p.eq
  rw [mul_add,mul_left_comm (3^M) (2^s)] at h
  omega

theorem no_odds (s y : ℕ) : oddSteps s y = 0 ↔ 2^s ∣ y := by
  constructor
  · intro h
    have p := OddBudget.only_halves (s:=0) (L:=s) (x:=y)
      (by simpa [oddSteps] using h)
    exact ⟨_,by simpa [orbit] using p⟩
  · rintro ⟨v,rfl⟩
    exact (halves s v).2

theorem Frame.clean (b : Odd B) (p : Frame B M a (w+2^s*V) r y)
    (h : Link (3^M) (shift B M) s w r u) :
    oddSteps s y = 0 ∧ Frame B M a V u (orbit shortcut s y) := by
  have e := cut_eq p
  rw [h.eq,← mul_add] at e
  have cop : Nat.Coprime (2^s) (weight B M a) :=
    (Nat.coprime_two_left.mpr (((show Odd (3:ℕ) from ⟨1,rfl⟩).pow).mul b)).pow_left s
  have d : 2^s ∣ weight B M a*y :=
    (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,e.symm⟩
  obtain ⟨v,f⟩ := cop.dvd_of_dvd_mul_left d
  subst y
  refine ⟨(halves s v).2,p.cap,h.stop,?_⟩
  rw [(halves s v).1]
  rw [mul_left_comm (weight B M a) (2^s),← mul_add] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e

theorem Frame.link (b : 0 < B) (p : Frame B M a (w+2^s*V) r y)
    (d : w < 2^s) (h : oddSteps s y = 0) :
    ∃ u, Link (3^M) (shift B M) s w r u := by
  obtain ⟨v,f⟩ := (no_odds s y).mp h
  have e := cut_eq p
  rw [f,mul_left_comm (weight B M a) (2^s),← mul_add] at e
  have t : 2^s ∣ r+3^M*w+(2^s-1)*shift B M :=
    (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,e⟩
  obtain ⟨u,g⟩ := t
  exact ⟨u,link_of_eq (Nat.le_mul_of_pos_right _ b) d p.room g⟩

theorem Frame.link_iff (b : Odd B) (p : Frame B M a (w+2^s*V) r y) (d : w < 2^s) :
    (∃ u, Link (3^M) (shift B M) s w r u) ↔ oddSteps s y=0 := by
  refine ⟨fun ⟨_,h⟩ => (p.clean b h).1,p.link ?_ d⟩
  obtain ⟨_,e⟩ := b
  omega

/-- A failed link on a single bit forces an odd shortcut. -/
theorem Frame.odd (b : Odd B) (p : Frame B M a (w+2*V) r y) (d : w < 2)
    (h : ¬∃ u, Link (3^M) (shift B M) 1 w r u) : y%2 = 1 := by
  have f : oddSteps 1 y ≠ 0 := mt (Frame.link_iff (s:=1) b p d).mpr h
  simp only [oddSteps] at f
  split at f <;> omega

theorem Frame.take (p : Frame B M a (w+2*V) r y) (d : w < 2) (l : a < M)
    (o : y%2=1) :
    Frame B M (a+1) V ((r+shift B M+3^M*w+weight B M (a+1))/2) (shortcut y) := by
  have t : 2*shortcut y = 3*y+1 := by
    rw [shortcut,ite_eq_right (by omega)]
    omega
  have k : weight B M a = 3*weight B M (a+1) := by
    unfold weight
    rw [← mul_assoc,← pow_succ',show M-(a+1)+1=M-a by omega]
  have e : r+shift B M+3^M*w+weight B M (a+1)+2*(3^M*V) =
      2*(weight B M (a+1)*shortcut y+shift B M) := by
    have f := p.eq
    rw [k] at f
    have g := congrArg (weight B M (a+1)*·) t
    linarith only [f,g]
  refine ⟨l,?_,?_⟩
  · have h : weight B M (a+1) ≤ shift B M :=
      Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have q : 0 < B := by
      by_contra! t
      have := p.room
      simp [shift,show B=0 by omega] at this
    have g := Nat.mul_le_mul_left (3^M) (show w ≤ B by omega)
    have f := p.room
    change 3^M*w ≤ shift B M at g
    omega
  · omega

end ConjectureLab.Collatz.Compressed
