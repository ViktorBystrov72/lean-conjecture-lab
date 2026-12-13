module

public import ConjectureLab.Pack18.Matrix
import Mathlib.Tactic.Ring

/-! # Eight-direction rows for local constraints -/
@[expose] public section
namespace ConjectureLab.Pack18.Packed

def window8 (x i : Nat) := (x >>> (128*i)) % base^8
def repeat4 (x z : Nat) := ones 4*word x z + base^4*(ones 4*word x (z+4))

theorem window_eq {n i : Nat} {f : Nat → Nat} (ok : ∀ j, j<n → f j < base)
    (h : i+8 ≤ n) :
    window8 (row n f) i = row 8 (fun j => f (i+j)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have low : row i f < base^i := sum_lt fun j hj => ok j (by omega)
  have mid : row 8 (fun j => f (j+i)) < base^8 := sum_lt fun j hj => ok _ (by omega)
  rw [window8,Nat.shiftRight_eq_div_pow,pow_mul,← show base = 2^128 from rfl,
      add_assoc,split,Nat.add_mul_div_left _ _ (pow_pos base_pos _),Nat.div_eq_of_lt low,
      zero_add,split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mid]
  exact row_ext fun j _ => by rw [Nat.add_comm j i]

theorem repeat4_eq {f : Nat → Nat} {z : Nat} (ok : ∀ j,j<8 → f j < base) (hz : z < 4) :
    repeat4 (row 8 f) z = row 8 (fun j => f (4*(j/4)+z)) := by
  rw [repeat4,row_word ok (show z<8 by omega),row_word ok (show z+4<8 by omega),
    constant,constant,show (8:Nat)=4+4 by decide,split 4 4]
  congr 1
  · exact row_ext fun i hi => by rw [show 4*(i/4)+z=z by omega]
  · congr 1
    exact row_ext fun i hi => by rw [show 4*((i+4)/4)+z=z+4 by omega]

end ConjectureLab.Pack18.Packed

namespace ConjectureLab.Pack18.Clip
open Packed

def radii (K i : Nat) :=
  ones 4 * inner K i + base^4 * (ones 4 * inner K (i+1))

theorem radii_eq (K i : Nat) :
    radii K i = row 8 (fun l => inner K (i+l/4)) := by
  rw [radii,constant,constant,show (8:Nat)=4+4 by decide,split 4 4]
  refine congrArg₂ Nat.add ?_ (congrArg (fun v => base^4*v) ?_)
  · exact row_ext fun l hl => by rw [show i+l/4=i by omega]
  · exact row_ext fun l hl => by rw [show i+(l+4)/4=i+1 by omega]

structure Octet where
  a : Nat
  b : Nat

def Matrix.octet (mat : Matrix) (i : Nat) : Octet :=
  ⟨window8 mat.posX (4*i),window8 mat.posY (4*i)⟩

def Octet.pick (o : Octet) (z : Nat) : Octet := ⟨repeat4 o.a z,repeat4 o.b z⟩

def axisRow (K i : Nat) (m : Mark) (l : Nat) := atMark K (i+l/4) (l%4) m

structure ExactOctet (o : Octet) (f : Nat → Raw) : Prop where
  a : o.a = row 8 (fun l => shift (f l).a)
  b : o.b = row 8 (fun l => shift (f l).b)

variable {K i e : Nat} {m : Mark} {mat : Matrix}

theorem small_shift {a : Int} (h : Good a) : shift a < base :=
  lt_of_le_of_lt (shift_le h) (by decide)

theorem Matrix.octet_exact (hm : mat.Matches K) (hk : Level K) (hi : i < K) (m : Mark) :
    ExactOctet (mat.octet i) (axisRow K i m) := by
  have h : 4*i + 8 ≤ lanes K := by unfold lanes; omega
  have hx (j : Nat) (hj : j < lanes K) : ax K false j < base := by
    unfold lanes at hj
    exact small_shift (good_axis hk (show j/4 ≤ K by omega) (j%4)).1
  have hy (j : Nat) (hj : j < lanes K) : ay K false j < base := by
    unfold lanes at hj
    exact small_shift (good_axis hk (show j/4 ≤ K by omega) (j%4)).2
  unfold Matrix.octet
  rw [hm.1]
  simp only [matrixBase,collect_row,window_eq hx h,window_eq hy h]
  constructor <;> apply row_ext <;> intro l hl <;>
    simp only [ax,ay,show (4*i+l)/4=i+l/4 by omega,show (4*i+l)%4=l%4 by omega] <;> rfl

theorem Matrix.pick_exact (hm : mat.Matches K) (hk : Level K) (hi : i < K) {z : Nat}
    (hz : z < 4) (m : Mark) :
    ExactOctet ((mat.octet i).pick z) (fun l => atMark K (i+l/4) z m) := by
  obtain ⟨a,b⟩ := Matrix.octet_exact hm hk hi m
  have x (l : Nat) (hl : l < 8) : shift (axisRow K i m l).a < base :=
    small_shift (good_axis hk (show i+l/4 ≤ K by omega) (l%4)).1
  have y (l : Nat) (hl : l < 8) : shift (axisRow K i m l).b < base :=
    small_shift (good_axis hk (show i+l/4 ≤ K by omega) (l%4)).2
  unfold Octet.pick
  rw [a,b,repeat4_eq x hz,repeat4_eq y hz]
  constructor <;> apply row_ext <;> intro l hl <;>
    simp only [axisRow,show (4*(l/4)+z)/4=l/4 by omega,show (4*(l/4)+z)%4=z by omega]

end ConjectureLab.Pack18.Clip
