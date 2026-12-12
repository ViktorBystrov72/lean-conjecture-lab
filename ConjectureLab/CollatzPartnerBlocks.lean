module

public import ConjectureLab.CollatzInverseLabels
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Largest binary prefix of a synchronized start

Two starts agree at a clock when both the states and the odd counts agree.
A common initial dilation of one start gives room to construct the other
one, even after prescribing its largest possible leading binary digits.
-/


@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

variable {x y z n t k r b : ℕ}

/-- Equality of both labels at one specified time. -/
def Meet (t x y : ℕ) : Prop :=
  orbit shortcut t x = orbit shortcut t y ∧ oddSteps t x = oddSteps t y

def Together (x y : ℕ) : Prop := ∃ t, Meet t x y

theorem Meet.advance (h : Meet t x y) (k : ℕ) : Meet (t+k) x y := by
  unfold Meet
  simp only [shortcut_orbit_add, oddSteps_add, h.1, h.2, and_self]

theorem Together.trans (h : Together x y) (g : Together y z) : Together x z := by
  obtain ⟨t,a⟩ := h
  obtain ⟨u,c⟩ := g
  have a' := a.advance u
  have c' := c.advance t
  rw [Nat.add_comm u] at c'
  exact ⟨t+u,a'.1.trans c'.1,a'.2.trans c'.2⟩

/-- Prepend k+r halvings to n. We seek starts y that agree after
k+r+t steps. Discarding k low bits of y keeps r fractional bits at the
scale of the original start. -/
def Partner (t k r n y : ℕ) : Prop := Meet (k+r+t) (2^(k+r)*n) y

theorem partner_iff :
    Partner t k r n y ↔ Path (k+r+t) (oddSteps t n) y (orbit shortcut t n) := by
  have p : Path t (oddSteps t n) n (orbit shortcut t n) := ⟨rfl,rfl⟩
  have q := p.pad (k+r)
  unfold Partner Meet Path
  rw [q.1,q.2]
  exact and_congr eq_comm eq_comm

/-- Integer part of the normalized terminal state at binary precision r. -/
def top (t r n : ℕ) := 2^(r+t)*orbit shortcut t n / 3^oddSteps t n

theorem Partner.bound (h : Partner t k r n y) : y / 2^k ≤ top t r n := by
  have p := partner_iff.mp h
  have le := (shortcut_envelope (k+r+t) y).1
  rw [p.1,p.2,Nat.add_assoc,pow_add,Nat.mul_assoc] at le
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  rw [Nat.mul_comm (y/2^k),Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans le

private theorem sources {d v : ℕ} (unit : 0 < d → ¬3 ∣ v) (count : b ≤ d)
    (budget : 4*d + 2*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S, Path k d y v := by
  rcases Nat.eq_zero_or_pos d with rfl | pos
  · obtain rfl : b = 0 := by omega
    exact ⟨{2^k*v},by simp,by simpa using halves k v⟩
  obtain ⟨S,card,h⟩ := inverse_tree (unit pos) count budget
  exact ⟨S,card,fun y hy => (h y hy).2⟩

/-- The upper bound is attained with multiplicity at least 2^b.
The last r+t steps on all these paths are halvings. -/
theorem many_top (n t r : ℕ) (count : b ≤ oddSteps t n)
    (budget : 4*oddSteps t n + 2*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S,
      Partner t k r n y ∧ y / 2^k = top t r n ∧
      Path k (oddSteps t n) y (2^(r+t)*orbit shortcut t n) := by
  have unit (pos : 0 < oddSteps t n) :
      ¬3 ∣ 2^(r+t)*orbit shortcut t n := by
    intro div
    rcases (Nat.prime_three.dvd_mul.mp div) with h | h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact unit_target pos h
  obtain ⟨S,card,h⟩ := sources unit count budget
  refine ⟨S,card,fun y hy => ?_⟩
  have p := h y hy
  have same := p.join (halves (r+t) (orbit shortcut t n))
  rw [Nat.add_zero, ← Nat.add_assoc] at same
  refine ⟨partner_iff.mpr same,?_,p⟩
  have eq := (shortcut_digit_split k y).2.2
  rw [p.1,p.2] at eq
  exact eq

/-- Exact recovery of the largest prefix, with padding linear in the
odd count and independent of the requested precision. -/
theorem greatest_top (n t r : ℕ) (budget : 4*oddSteps t n ≤ k) :
    IsGreatest {q | ∃ y, Partner t k r n y ∧ y / 2^k = q} (top t r n) := by
  obtain ⟨S,hS,h⟩ := many_top n t r (Nat.zero_le _) (by simpa using budget)
  obtain ⟨y,hy⟩ := card_pos.mp (hS.symm ▸ Nat.two_pow_pos 0)
  refine ⟨⟨y,(h y hy).1,(h y hy).2.1⟩,?_⟩
  rintro _ ⟨z,p,rfl⟩
  exact p.bound


/-- After forgetting the lowest k bits one only needs a ternary
extension z of the remaining head. The number of appended ternary digits
is charged against the original odd count. -/
def Extension (t r n q : ℕ) : Prop :=
  ∃ d z, (0 < d → ¬3 ∣ z) ∧ z / 3^d = q ∧
    orbit shortcut (r+t) z = orbit shortcut t n ∧
    d + oddSteps (r+t) z = oddSteps t n

theorem Partner.extend (h : Partner t k r n y) : Extension t r n (y / 2^k) := by
  have p := partner_iff.mp h
  rw [Nat.add_assoc] at p
  have hit := p.1
  have cost := p.2
  rw [shortcut_orbit_add] at hit
  rw [oddSteps_add] at cost
  exact ⟨oddSteps k y,orbit shortcut k y,unit_target,
    (shortcut_digit_split k y).2.2.symm,hit,cost⟩

/-- By k = 4a every attainable head at this precision is present.
Increasing the padding further can add starts but no new heads. -/
theorem stable_heads {q : ℕ} (budget : 4*oddSteps t n ≤ k) :
    (∃ y, Partner t k r n y ∧ y / 2^k = q) ↔ Extension t r n q := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact h.extend
  · rintro ⟨d,z,u,eq,hit,cost⟩
    obtain ⟨S,hS,f⟩ := sources (k := k) u (Nat.zero_le d) (by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (hS.symm ▸ Nat.two_pow_pos 0)
    have p := f y hy
    refine ⟨y,partner_iff.mpr ?_,?_⟩
    · have a := p.join (show Path (r+t) (oddSteps (r+t) z) z (orbit shortcut t n)
          from ⟨hit,rfl⟩)
      rwa [← Nat.add_assoc,cost] at a
    · rw [(shortcut_digit_split k y).2.2,p.1,p.2,eq]

end Partners
end ConjectureLab.Collatz
