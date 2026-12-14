module

public import ConjectureLab.CollatzFirstFromAbove
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Disjoint intervals of simultaneous first arrivals

Reserve extra binary digits to separate the rows indexed by the
trailing residue. A bound on the affine offset then gives first
arrival from above for every individual member of every row.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Frontier Positions

variable {t r h c c' i j D k d b x y z X L : ℕ}

def digits (r D : ℕ) := r+D+r+1

def tag (r D c : ℕ) := (2^(r+D)+1)*c

theorem tag_mod (r D c : ℕ) : tag r D c % 2^r = c%2^r := by
  unfold tag
  rw [add_mul,one_mul,pow_add,mul_assoc,Nat.mul_add_mod]

theorem tag_room (hc : c < 2^r) (li : i ≤ D) :
    i < 2^(r+D)+1 ∧ tag r D c+i < 2^digits r D := by
  have p : D < 2^(r+D) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have q := Nat.mul_le_mul_left (2^(r+D)+1) (show c+1 ≤ 2^r by omega)
  rw [mul_add,mul_one] at q
  have g := Nat.le_mul_of_pos_left (2^r) (Nat.two_pow_pos (r+D))
  unfold tag digits
  rw [pow_succ,pow_add 2 (r+D)]
  rw [add_mul _ _ (2^r),one_mul] at q
  omega

theorem disjoint (hc : c < 2^r) (hc' : c' < 2^r)
    (p : y%2^digits r D=tag r D c) (q : z%2^digits r D=tag r D c')
    (li : i ≤ D) (lj : j ≤ D) (eq : y+i=z+j) :
    c=c' ∧ y=z ∧ i=j := by
  obtain ⟨a,f⟩ := tag_room hc li
  obtain ⟨u,g⟩ := tag_room hc' lj
  have e : tag r D c+i = tag r D c'+j := by
    have m : y ≡ tag r D c [MOD 2^digits r D] :=
      p.trans (Nat.mod_eq_of_lt (by omega)).symm
    have n : z ≡ tag r D c' [MOD 2^digits r D] :=
      q.trans (Nat.mod_eq_of_lt (by omega)).symm
    have l := m.add_right i
    rw [eq] at l
    exact (Nat.mod_eq_of_lt f).symm.trans
      (Eq.trans (l.symm.trans (n.add_right j)) (Nat.mod_eq_of_lt g))
  have e₁ := congrArg (fun v => v%(2^(r+D)+1)) e
  simp only [tag,Nat.mul_add_mod,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt u] at e₁
  unfold tag at e
  have e₂ := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^(r+D)))
    (Nat.add_right_cancel (e.trans (by rw [e₁] : (2^(r+D)+1)*c'+j = (2^(r+D)+1)*c'+i)))
  exact ⟨e₂,by omega,e₁⟩

/-- At ordinary time t+d every member hits x for the first time
from above. Every start lies in the same binary interval and its
normalized affine offset is strictly below 2^(-L). -/
def Rows (t d x k L r D b : ℕ) : Prop :=
  ∃ X : ℕ, ∀ c < 2^r, ∃ S : Finset ℕ, S.card=2^b ∧ ∀ y ∈ S,
    y%2^r=c ∧ y%2^digits r D=tag r D c ∧
    ∀ i ≤ D, (y+i)/2^k=X ∧ First t d (y+i) x ∧
      2^L*(2^t*x) < 2^L*(3^d*(y+i)) + 2^t

theorem Rows.cover (h : Rows t d x k L r D b) : ∃ y, Path t d y x := by
  obtain ⟨_,a⟩ := h
  obtain ⟨S,e,p⟩ := a 0 (Nat.two_pow_pos _)
  obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos _)
  exact ⟨_,((p y hy).2.2 0 (Nat.zero_le _)).2.1.1⟩

theorem rows_of_table (px : 0 < x) (l : 2 ≤ L)
    (p : Near t d z (2^L*x)) (le : z ≤ X)
    (f : Table (2^k*z) d k X (digits r D) D b) : Rows (k+t+L) d x k L r D b := by
  have pz : 0 < z := by
    by_contra! a
    have m := image_of_path p.1
    rw [show z=0 by omega,zero_image] at m
    exact (Nat.mul_pos (Nat.two_pow_pos t) (Nat.mul_pos (Nat.two_pow_pos L) px)).ne m
  refine ⟨X,fun c hc => ?_⟩
  obtain ⟨S,e,g⟩ := f (tag r D c) (by simpa using
    (tag_room hc (Nat.zero_le D)).2)
  refine ⟨_,e,fun y hy => ?_⟩
  obtain ⟨q,h⟩ := g y hy
  have u : y ≡ tag r D c [MOD 2^digits r D] :=
    q.trans (Nat.mod_eq_of_lt (by simpa using (tag_room hc (Nat.zero_le D)).2)).symm
  have a := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (show r ≤ digits r D by unfold digits; omega)) u
  refine ⟨Eq.trans a ((tag_mod _ _ _).trans (Nat.mod_eq_of_lt hc)),q,fun i li => ?_⟩
  obtain ⟨v,w⟩ := h i li
  have s : 2^k*z ≤ y+i := by
    apply (Nat.mul_le_mul_left (2^k) le).trans
    rw [← v]
    exact Nat.mul_div_le _ _
  have hp := (p.pad k).replace (Nat.mul_pos (Nat.two_pow_pos _) pz) w s
  refine ⟨v,hp.first px l,?_⟩
  have A := Nat.mul_lt_mul_of_pos_left hp.2 (Nat.two_pow_pos L)
  rw [pow_add 2 (k+t)]
  linarith only [A]


def rowDepth (r D b : ℕ) := depth (digits r D) D+1+b

def rowWidth (r D b : ℕ) := widthBits (digits r D) D b

/-- Spend k initial halvings on the prescribed residues and
multiplicity, and another L halvings on first arrival and accuracy. -/
theorem rows_of_tight (u : ¬3 ∣ x) (l : 2 ≤ L) (p : Tight d t)
    (lo : rowDepth r D b ≤ d) (room : rowWidth r D b ≤ k) :
    Rows (k+t+L) d x k L r D b := by
  have px : 0 < x := by omega
  obtain ⟨z,w,a⟩ := p _ (scale_unit u L)
  have q : Near t d z (2^L*x) := ⟨w,a⟩
  have pz : 0 < z := by
    by_contra! v
    have m := image_of_path w
    rw [show z=0 by omega,zero_image] at m
    exact (Nat.mul_pos (Nat.two_pow_pos t) (Nat.mul_pos (Nat.two_pow_pos L) px)).ne m
  obtain ⟨X,g,f⟩ := family_of_witness (n := 2^k*z) (Nat.mul_pos (Nat.two_pow_pos _) pz)
    (grow_scale d k z) (by decide : 0 < 1)
    ((one_iff (depth (digits r D) D) _).mpr le_rfl) room lo
  exact rows_of_table px l q g
    (to_table f (by unfold rowWidth widthBits at room; omega) (by unfold rowDepth at lo; omega))

end
end Fusion
end ConjectureLab.Collatz
