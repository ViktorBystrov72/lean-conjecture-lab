module

public import ConjectureLab.CollatzOffsetDigits
public import ConjectureLab.CollatzOddBudgetClock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One scaled product for a whole range of odd counts

With an incoming carry K and an odd budget M, a block can end at a
smaller count. The unused power of three stays in the outgoing carry.
This also works for a symbolically supplied product.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OffsetGraph

open Positions Partners Delays

variable {x y s h k a d b w z M C K V X Q t : ℕ}

/-- A block of s binary places, containing the digit string C.
K and V are the incoming and outgoing carries. -/
def Part (s M K C a V : ℕ) :=
  a ≤ M ∧ ∃ w, Pattern s a w ∧ K + 3^(M-a)*w = C + 2^s*V

theorem part_iff (eq : K+3^M*z ≡ C [MOD 2^s])
    (g : decode s z = (b,w)) :
    Part s M K C a V ↔ a = b ∧ a ≤ M ∧ K+3^(M-a)*w=C+2^s*V := by
  constructor
  · rintro ⟨le,u,p,e⟩
    have r : K+3^(M-a)*u ≡ C [MOD 2^s] :=
      e ▸ (show C+2^s*V ≡ C [MOD 2^s] by simp [Nat.ModEq])
    rw [← Nat.sub_add_cancel le,pow_add,mul_assoc] at eq
    have f := (decode_iff.mpr ⟨p,
      Nat.ModEq.cancel_left_of_coprime (Routing.pow32 _ _).symm
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl K) (r.trans eq.symm))⟩).symm.trans g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact ⟨rfl,le,e⟩
  rintro ⟨rfl,le,e⟩
  exact ⟨le,w,(decode_iff.mp g).1,e⟩

theorem Part.cap (p : Part s M K C a V) (h : K+3^M ≤ 3^d) :
    V+3^(M-a) ≤ 3^d := by
  obtain ⟨le,u,g,f⟩ := p
  exact digit_cap g (by rw [Nat.add_sub_of_le le]; exact h) f

/-- The number of visible nonzero digits is at most twice the
number of positions actually used, even for a loose upper bound M. -/
theorem Part.occupied_le {L : ℕ} (p : Part s M 0 C a V) (low : C < 2^s)
    (h : 3^M < 2^L) (k : ℕ) : occupied L k C ≤ 2*a := by
  obtain ⟨le,u,g,f⟩ := p
  have t := carry_bound (K:=0) (e:=M-a) g h (by rw [zero_add,Nat.add_sub_of_le le]) k
  have r := (occupied_mod_le L k s _).trans t
  rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low] at r
  simpa using r

theorem parts (l : C < 2^h) :
    Part (h+k) M K (C+2^h*X) d V ↔
      ∃ a b J, a+b=d ∧ Part h M K C a J ∧ Part k (M-a) J X b V := by
  constructor
  · rintro ⟨le,w,p,g⟩
    obtain ⟨a,b,u,v,rfl,f,r,rfl⟩ := split p (Nat.le_add_right h k)
    rw [Nat.add_sub_cancel_left] at r
    rw [pow_add 2,add_assoc C, mul_assoc (2^h),← mul_add (2^h)] at g
    have eq : K+3^(M-a)*u+2^h*(3^(M-(a+b))*v) =
        C+2^h*(X+2^k*V) := by
      rw [← g]
      have e : 3^(M-a)=3^(M-(a+b))*3^b := by rw [← pow_add]; congr 1; omega
      rw [e]
      ring
    let j := 3^(M-(a+b))*v
    have bound : j ≤ X+2^k*V := by
      by_contra! bad
      have t := Nat.mul_le_mul_left (2^h) (show X+2^k*V+1 ≤ j by omega)
      rw [Nat.mul_succ] at t
      unfold j at t
      omega
    refine ⟨a,b,X+2^k*V-j,rfl,⟨by omega,u,f,?_⟩,by omega,v,r,?_⟩
    · have t := Nat.mul_le_mul_left (2^h) bound
      rw [Nat.mul_sub]
      unfold j at *
      omega
    rw [Nat.sub_sub]
    exact Nat.sub_add_cancel bound
  rintro ⟨a,b,J,rfl,⟨la,u,f,p⟩,lb,v,r,g⟩
  refine ⟨by omega,_,join f r,?_⟩
  have e : 3^(M-a)=3^(M-(a+b))*3^b := by rw [← pow_add]; congr 1; omega
  rw [e] at p
  rw [Nat.sub_sub] at g
  rw [pow_add]
  linarith only [p,congrArg (fun i => 2^h*i) g]

theorem part_skip :
    Part (h+k) M 0 (2^h*X) d V ↔ Part k M 0 X d V := by
  have e : 0+3^M*0 ≡ 0 [MOD 2^h] := by simp [Nat.ModEq]
  have p := fun a J => part_iff (a:=a) (V:=J) e
    (zero_digit h 0 (by rfl))
  simpa [p] using (parts (k:=k) (M:=M) (K:=0) (V:=V) (X:=X) (d:=d)
    (Nat.two_pow_pos h))

theorem cut_product (low : C < 2^s) (product : 3^M*x+C=2^s*Q) :
    (∃ V, Part s M 0 C a V ∧ Q+V=3^(M-a)*y) ↔ Path s a x y ∧ a ≤ M := by
  have eq (le : a ≤ M) : 3^(M-a)*3^a=3^M := by rw [← pow_add,Nat.sub_add_cancel le]
  constructor
  · rintro ⟨V,⟨le,w,f,r⟩,g⟩
    refine ⟨path_exact.mpr ⟨w,f,?_⟩,le⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^(M-a) by positivity)
    rw [mul_add,← mul_assoc,eq le,mul_left_comm _ (2^s),← g]
    linarith only [r,product]
  rintro ⟨p,le⟩
  obtain ⟨w,f,r⟩ := Positions.of_path p
  have q := congrArg (fun i => 3^(M-a)*i) r
  simp only [mul_add,← mul_assoc,eq le] at q
  have big : Q ≤ 3^(M-a)*y := by
    by_contra! bad
    have t := Nat.mul_le_mul_left (2^s) (show 3^(M-a)*y+1 ≤ Q by omega)
    linarith only [product,t,q,low,Nat.zero_le (3^(M-a)*w)]
  refine ⟨3^(M-a)*y-Q,⟨le,w,f,?_⟩,Nat.add_sub_of_le big⟩
  have t := Nat.mul_le_mul_left (2^s) big
  rw [Nat.mul_sub]
  have e : 2^s*(3^(M-a)*y)+C = 2^s*Q + 3^(M-a)*w := by
    linarith only [product,q]
  omega

theorem scaled_clock (low : C < 2^s) (product : 3^M*x+C=2^s*Q)
    (lo : 2^s ≤ x) (hi : x < 2^(s+1)) :
    Clock x t d ∧ d ≤ M ↔
    ∃ a y V k b, Part s M 0 C a V ∧ Q+V=3^(M-a)*y ∧ Clock y k b ∧
      t=s+k ∧ d=a+b ∧ k+b ≤ 3*M+1-a ∧ d ≤ M := by
  constructor
  · rintro ⟨c,le⟩
    obtain ⟨k,b,g,e,f⟩ := (OddBudget.cut_iff lo).mp c
    obtain ⟨V,p,q⟩ := (cut_product (a:=oddSteps s x) (y:=orbit shortcut s x)
      low product).mpr ⟨⟨rfl,rfl⟩,by omega⟩
    have := OddBudget.length_upper c hi le
    exact ⟨_,_,V,k,b,p,q,g,e,f,by omega,le⟩
  rintro ⟨a,y,V,k,b,p,q,c,e,f,_,le⟩
  have v := ((cut_product low product).mp ⟨V,p,q⟩).1
  exact ⟨(OddBudget.cut_iff lo).mpr ⟨k,b,by rwa [v.1],e,by rwa [v.2]⟩,le⟩

end ConjectureLab.Collatz.OffsetGraph
