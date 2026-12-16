module

public import ConjectureLab.CollatzSparseWindowWitness
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared suffixes among unusually long pairs

Fix an input width n, an excess parameter k and a zero length c.
If the first two odd lengths have sum greater than n+k, nearby
values of the first length force a common suffix. The starts
between two such hits are determined by a single geometric rule.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive
namespace TwoRuns

section

variable {n a b c x y z L k h i j D : ℕ}

structure Excess (n k x a c : ℕ) : Prop where
  pos : 0 < x
  size : x < 2^n
  zeros : 0 < c
  run : Piece x a c
  long : ∃ b, n+k < a+b ∧ 2^b ∣ orbit shortcut (a+c) x+1

theorem Excess.bits (e : Excess n k x a c) : 0 < a ∧ a ≤ n ∧ k+c < 2*a := by
  obtain ⟨b,long,d⟩ := e.long
  have an := (dimensions e.pos e.size e.run d).1
  have r := triangle e.size e.run d an long
  exact ⟨by omega,an,r⟩

theorem Excess.next_odd (e : Excess n k x a c) :
    orbit shortcut (a+c) x % 2=1 := by
  obtain ⟨b,long,d⟩ := e.long
  have an := e.bits.2.1
  have v := (pow_dvd_pow 2 (show 1 ≤ b by omega)).trans d
  rw [pow_one] at v
  omega

theorem Excess.jump_eq (e : Excess n k x a c) :
    jump x = ⟨a,c,orbit shortcut (a+c) x⟩ := by
  let y := orbit shortcut (a+c) x
  obtain ⟨q,m⟩ := e.run.divides
  have h : 2^c*y+1=3^a*q := by
    have f := e.run.formula
    rw [m,mul_left_comm] at f
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) f
  have odd : q%2=1 := by
    by_contra! bad
    have d : 2 ∣ 3^a*q := dvd_mul_of_dvd_right (by omega : 2 ∣ q) _
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero e.zeros.ne'
    rw [hr,pow_succ',mul_assoc] at h
    omega
  obtain ⟨f,g⟩ := split_eq m odd
  have b : 3^a*q-1=2^c*y := by omega
  obtain ⟨p,r⟩ := split_eq b e.next_odd
  change Jump.mk (trailing (x+1)) (trailing (powerThree (trailing (x+1))*oddPart (x+1)-1))
    (oddPart (powerThree (trailing (x+1))*oddPart (x+1)-1)) = _
  rw [f,g,powerThree_eq,p,r]

theorem Excess.source_odd (e : Excess n k x a c) : x%2=1 := by
  have v := (pow_dvd_pow 2 e.bits.1).trans e.run.divides
  rw [pow_one] at v
  omega

theorem Excess.raw (e : Excess n k x a c) :
    3^a*(x+1)+2^a*2^c ≡ 2^a [MOD 2^(n+k+1+c)] := by
  obtain ⟨b,long,d⟩ := e.long
  have u : 2^(n+k+1+c) ∣ 2^a*2^c*(orbit shortcut (a+c) x+1) := by
    apply (pow_dvd_pow 2 (show n+k+1+c ≤ a+c+b by omega)).trans
    rw [pow_add,pow_add]
    exact Nat.mul_dvd_mul_left _ d
  rw [← e.run.formula,
    show 2^a*(2^c*orbit shortcut (a+c) x+1)+2^a*2^c=
      2^a*2^c*(orbit shortcut (a+c) x+1)+2^a by ring]
  exact Nat.add_modEq_right_iff.mpr u

theorem Excess.near (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (close : 3^h < 2^(k+1+c)) :
    2^h*(x+1)=3^h*(y+1) := by
  have v := e.raw.mul_left (2^h)
  rw [mul_add,← mul_assoc (2^h) (2^a),← pow_add,add_comm h a] at v
  have t := f.raw
  rw [pow_add 3,mul_assoc (3^a)] at t
  rw [mul_left_comm (2^h) (3^a)] at v
  have r := Nat.ModEq.add_right_cancel' _ (v.trans t.symm)
  have cop : Nat.Coprime (2^(n+k+1+c)) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have eq := r.cancel_left_of_coprime cop
  have high (z b : ℕ) (size : z < 2^n) (small : b < 2^(k+1+c)) :
      b*(z+1) < 2^(n+k+1+c) := by
    rw [show n+k+1+c=k+1+c+n by omega,pow_add]
    exact (Nat.mul_le_mul_left b (show z+1 ≤ 2^n from size)).trans_lt
      (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _))
  rwa [Nat.ModEq,Nat.mod_eq_of_lt (high _ _ e.size
    ((Nat.pow_le_pow_left (by decide : 2≤3) h).trans_lt close)),
    Nat.mod_eq_of_lt (high _ _ f.size close)] at eq

theorem Excess.meet (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (close : 3^h < 2^(k+1+c)) :
    Piece y h 0 ∧ orbit shortcut h y=x ∧
      orbit shortcut (a+h+c) y=orbit shortcut (a+c) x := by
  obtain ⟨w,eq⟩ := Piece.of_formula (a:=h) (c:=0) (x:=y) (y:=x)
    (by simpa only [pow_zero,one_mul] using e.near f close)
  rw [Nat.add_zero] at eq
  refine ⟨w,eq,?_⟩
  rw [show a+h+c=h+(a+c) by omega,shortcut_orbit_add,eq]

theorem Excess.between (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (close : 3^h < 2^(k+1+c)) (le : i ≤ h) :
    ∃ z, y ≤ z ∧ z ≤ x ∧ Excess n k z (a+i) c ∧ 2^i*(x+1)=3^i*(z+1) := by
  obtain ⟨w,_,_⟩ := e.meet f close
  obtain ⟨q,back⟩ := w.divides
  have front : x+1=3^h*q := by
    have u := e.near f close
    rw [back,mul_left_comm (3^h)] at u
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) u
  let z := 2^i*(3^(h-i)*q)-1
  have pq : 0 < q := by
    by_contra! bad
    have := Nat.eq_zero_of_le_zero bad
    rw [this,mul_zero] at back
    omega
  have mid : z+1=2^i*(3^(h-i)*q) := Nat.sub_add_cancel (show 0 < 2^i*(3^(h-i)*q) by positivity)
  have id : 2^i*(x+1)=3^i*(z+1) := by
    rw [mid,front,mul_left_comm (3^i),← mul_assoc (3^i),← pow_add,Nat.add_sub_of_le le]
  have hi : z ≤ x := by
    have r := Nat.mul_le_mul_right (z+1) (Nat.pow_le_pow_left (by decide : 2≤3) i)
    exact Nat.le_of_succ_le_succ
      (Nat.le_of_mul_le_mul_left (r.trans id.ge) (Nat.two_pow_pos _))
  have lo : y ≤ z := by
    have r := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) (h-i))
    have s := Nat.mul_le_mul_left (2^i) r
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le,← back,← mid] at s
    omega
  have form : 2^(a+i)*(2^c*orbit shortcut (a+c) x+1)=3^(a+i)*(z+1) := by
    rw [pow_add,pow_add,mul_assoc (3^a),← id,mul_left_comm (3^a),← e.run.formula]
    ring
  obtain ⟨v,eq⟩ := Piece.of_formula form
  obtain ⟨b,long,d⟩ := e.long
  exact ⟨z,lo,hi,⟨f.pos.trans_le lo,hi.trans_lt e.size,e.zeros,v,b,by omega,by rwa [eq]⟩,id⟩

theorem Excess.band (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (close : 3^h < 2^(k+1+c)) (large : 2^n ≤ 2*(y+1)) : h ≤ 1 := by
  by_contra! bad
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h by omega)
  have r : 2*2^h < 3^h := by
    rw [hj,pow_add,pow_add]
    have v := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
    linarith only [v,Nat.two_pow_pos j]
  have v := Nat.mul_lt_mul_of_pos_right r (Nat.succ_pos y)
  have u := Nat.mul_le_mul_left (2^h) ((show x+1 ≤ 2^n from e.size).trans large)
  linarith only [v,u,e.near f close]

theorem Excess.primitive (e : Excess n k x a c) (f : Excess n k y (a+h) c)
    (close : 3^h < 2^(k+1+c)) (prim : ¬3 ∣ x+1) : h=0 := by
  by_contra! bad
  have d : 3 ∣ 2^h*(x+1) := by
    rw [e.near f close]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 bad) _
  exact prim (((by decide : Nat.Coprime 3 2).pow_right h).dvd_of_dvd_mul_left d)

def width (k c : ℕ) := (k+c)/2+1

theorem grouped (same : a/width k c=(a+h)/width k c) : 3^h < 2^(k+1+c) := by
  have r := (Nat.div_lt_iff_lt_mul (by unfold width; omega : 0 < width k c)).mp
    (show (a+h)/width k c < a/width k c+1 by omega)
  rw [add_mul,one_mul] at r
  have u := Nat.div_mul_le_self a (width k c)
  have small : 2*h < k+1+c := by unfold width at r u; omega
  have ge : 3^h ≤ (2:ℕ)^(2*h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact ge.trans_lt (Nat.pow_lt_pow_right (by decide) small)

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
