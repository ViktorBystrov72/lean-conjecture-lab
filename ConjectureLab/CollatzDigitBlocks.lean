module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity

/-!
# A recurrent state of a finite reader of base-b digits

On a fixed family of prefix intervals, every sufficiently long subinterval
contains an input ending in the same state. We only use positive prefixes.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset
open scoped Classical
noncomputable section

variable {σ : Type*} {b j k p q B J : ℕ} {s : ℕ → σ}

/-- Equal states stay equal upon appending the same digit. -/
def Reader (b : ℕ) (s : ℕ → σ) : Prop :=
  ∀ p q, 0 < p → 0 < q → s p = s q → ∀ i < b, s (p*b+i) = s (q*b+i)

def rows (s : ℕ → σ) (J p : ℕ) : Finset σ :=
  (range J).image fun r => s (p*J+r)

theorem mem_rows {a : σ} : a ∈ rows s J p ↔ ∃ r < J, s (p*J+r) = a := by
  simp [rows]

theorem Reader.suffix (h : Reader b s) (v : 1 < b)
    (a : 0 < p) (c : 0 < q) (e : s p = s q) (j : ℕ) :
    ∀ i < b^j, s (p*b^j+i) = s (q*b^j+i) := by
  induction j with
  | zero =>
    intro i d
    rw [pow_zero] at d
    simpa [show i = 0 by omega] using e
  | succ j ih =>
    intro i d
    have bp : 0 < b := by omega
    have g := (Nat.div_lt_iff_lt_mul bp).mpr (by rwa [pow_succ] at d : i < b^j*b)
    have r := h _ _ (by positivity : 0 < p*b^j+i/b) (by positivity : 0 < q*b^j+i/b)
      (ih _ g) _ (Nat.mod_lt i bp)
    simpa only [pow_succ,add_mul,mul_assoc,Nat.add_assoc,
      Nat.div_add_mod' i b] using r

theorem Reader.repeat [Finite σ] (h : Reader b s) (v : 1 < b) :
    ∃ J B : ℕ, 0 < J ∧ 1 < B ∧ Reader J s ∧ Reader B s ∧
      ∀ p > 0, rows s (B*J) p = rows s J p := by
  let _ := Fintype.ofFinite σ
  let M : ℕ → σ → σ → Prop := fun j a c =>
    ∃ p > 0, s p = a ∧ c ∈ rows s (b^j) p
  have l (i : ℕ) (p : ℕ) (a : 0 < p) (c : σ) :
      M i (s p) c ↔ c ∈ rows s (b^i) p := by
    constructor
    · rintro ⟨q,d,e,u⟩
      obtain ⟨r,w,g⟩ := mem_rows.mp u
      exact mem_rows.mpr ⟨r,w,(h.suffix v d a e _ _ w).symm.trans g⟩
    exact fun z => ⟨p,a,rfl,z⟩
  have f : ∃ i j, i < j ∧ M i = M j := by
    obtain ⟨i,j,g,d⟩ := Finite.exists_ne_map_eq_of_infinite M
    rcases lt_or_gt_of_ne g with r|r
    · exact ⟨i,j,r,d⟩
    exact ⟨j,i,r,d.symm⟩
  obtain ⟨i,j,g,d⟩ := f
  have bp : 0 < b := by omega
  refine ⟨b^i,b^(j-i),by positivity,one_lt_pow₀ v (by omega),
    fun _ _ a z e => h.suffix v a z e i,fun _ _ a z e => h.suffix v a z e (j-i),
    fun p a => ?_⟩
  rw [← pow_add,Nat.sub_add_cancel g.le]
  ext c
  rw [← l j p a c,← l i p a c,d]

theorem expand_rows (s : ℕ → σ) (p : ℕ) (v : j < B) :
    rows s J (p*B+j) ⊆ rows s (B*J) p := by
  intro c f
  obtain ⟨r,w,g⟩ := mem_rows.mp f
  have z := Nat.mul_le_mul_right J (Nat.succ_le_of_lt v)
  rw [Nat.succ_mul] at z
  exact mem_rows.mpr ⟨j*J+r,by omega,by rwa [add_mul,mul_assoc,Nat.add_assoc] at g⟩

private theorem realize (s : ℕ → σ) (a : 0 < J) (v : 1 < B)
    (h : ∀ p > 0, rows s (B*J) p = rows s J p) :
    ∃ p > 0, ∃ c : σ, ∀ k i : ℕ, i < B^k → c ∈ rows s J (p*B^k+i) := by
  let A : Set ℕ := {n | ∃ p > 0, (rows s J p).card = n}
  have f : A.Nonempty := ⟨_,1,by decide,rfl⟩
  obtain ⟨p,hp,z⟩ := Nat.sInf_mem f
  have g (x : ℕ) (l : 0 < x) (m : rows s J x = rows s J p) (j : ℕ) (u : j < B) :
      rows s J (x*B+j) = rows s J p := by
    have r := expand_rows (J:=J) s x u
    rw [h x l,m] at r
    have bp : 0 < B := by omega
    have d : 0 < x*B+j := by positivity
    exact eq_of_subset_of_card_le r (z.trans_le (Nat.sInf_le (s:=A) ⟨_,d,rfl⟩))
  have r (k : ℕ) : ∀ i < B^k, rows s J (p*B^k+i) = rows s J p := by
    induction k with
    | zero =>
      intro i b
      simp [show i = 0 by rw [pow_zero] at b; omega]
    | succ k ih =>
      intro i b
      have bp : 0 < B := by omega
      have u := (Nat.div_lt_iff_lt_mul bp).mpr (by rwa [pow_succ] at b : i < B^k*B)
      have l := g _ (by positivity) (ih _ u) _ (Nat.mod_lt i bp)
      simpa only [pow_succ,add_mul,mul_assoc,Nat.add_assoc,Nat.div_add_mod' i B] using l
  refine ⟨p,hp,s (p*J+0),fun k i b => ?_⟩
  rw [r k i b]
  exact mem_rows.mpr ⟨0,a,rfl⟩

/-- A fixed output state occurs in every interval of length 2J inside
the prefix interval with endpoints P B^k and (P+1) B^k. -/
def Recurs (s : ℕ → σ) (c : σ) (P B J : ℕ) : Prop :=
  ∀ k x : ℕ, P*B^k ≤ x → x+2*J ≤ (P+1)*B^k → ∃ i < 2*J, s (x+i) = c

theorem recurs_of_rows {c : σ} (a : 0 < J)
    (r : ∀ k i : ℕ, i < B^k → c ∈ rows s J (p*B^k+i)) : Recurs s c (p*J) B J := by
  intro k x g t
  have u : p*B^k*J ≤ x := by rwa [Nat.mul_right_comm] at g
  have w : x+2*J ≤ (p*B^k+B^k)*J := by
    rw [add_mul,Nat.mul_right_comm] at t
    rw [add_mul]
    have d := Nat.le_mul_of_pos_right (B^k) a
    omega
  have j : p*B^k ≤ x/J := (Nat.le_div_iff_mul_le a).mpr u
  have b := Nat.div_add_mod' x J
  have d := Nat.mod_lt x a
  let q := x/J+1
  have lb : p*B^k ≤ q := by unfold q; omega
  have ub : q < p*B^k+B^k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=J)
    unfold q
    rw [Nat.succ_mul]
    omega
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le lb
  have f := r k i (by omega)
  rw [← e] at f
  obtain ⟨j,z,o⟩ := mem_rows.mp f
  have b₁ : x ≤ q*J+j := by unfold q; rw [Nat.succ_mul]; omega
  have b₂ : q*J+j < x+2*J := by unfold q; rw [Nat.succ_mul]; omega
  exact ⟨q*J+j-x,by omega,by rwa [Nat.add_sub_of_le b₁]⟩

theorem Reader.recurrent [Finite σ] (h : Reader b s) (v : 1 < b) :
    ∃ (c : σ) (P B J : ℕ), 0 < P ∧ 1 < B ∧ 0 < J ∧ Recurs s c P B J := by
  obtain ⟨J,B,a,m,_,_,y⟩ := h.repeat v
  obtain ⟨p,l,c,r⟩ := realize s a m y
  exact ⟨c,p*J,B,J,by positivity,m,a,recurs_of_rows a r⟩

end
end ConjectureLab.Collatz.Digit
