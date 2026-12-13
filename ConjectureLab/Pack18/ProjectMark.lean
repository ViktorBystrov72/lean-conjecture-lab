module

public import ConjectureLab.Pack18.OctetBounds
import Mathlib.Tactic.Ring

/-! # Projecting a rack mark onto a packed row of normals -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

variable {K i : Nat} {o : Octet} {f : Nat → Raw}

def Octet.proj (o : Octet) (m : Mark) :=
  o.a*Rack.mx m + o.b*Rack.my m + ones 8*origin -
    ones 8*(offset*(Rack.mx m + Rack.my m))

def shiftedRhs (v : Int) := ((origin:Int)+v).toNat

theorem proj_eq (hk : Level K) (hi : i < K) (m : Mark) (z : Nat → Nat)
    (h : ExactOctet o (fun l => atMark K (i+l/4) (z l) m)) :
    o.proj m = row 8 (fun l => shiftedRhs (atMark K (i+l/4) (z l) m).k) := by
  rw [Octet.proj,h.a,h.b,row_mul,row_mul,row_add,constant,row_add,constant]
  apply Nat.sub_eq_of_eq_add
  rw [row_add]
  apply row_ext
  intro l hl
  have he : i+l/4 ≤ K := by omega
  have x := (good_axis hk he (z l)).1.1
  have y := (good_axis hk he (z l)).2.1
  have w := at_size hk he (z l) m
  have pos : 0 ≤ (origin:Int)+(atMark K (i+l/4) (z l) m).k := by
    norm_num [origin]; omega
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,shift,shiftedRhs,Int.toNat_of_nonneg pos]
  simp only [atMark,Int.toNat_of_nonneg (show 0 ≤ (offset:Int) + nx K (i+l/4) (z l) by omega),
    Int.toNat_of_nonneg (show 0 ≤ (offset:Int) + ny K (i+l/4) (z l) by omega)]
  ring

theorem diff_eq {x y : Nat → Int} {w : Nat}
    (size : ∀ l, l < 8 → -(w:Int) ≤ x l ∧ -(w:Int) ≤ y l ∧ y l ≤ w + x l) :
    row 8 (fun l => ((w:Int) + x l).toNat) + ones 8*w -
      row 8 (fun l => ((w:Int) + y l).toNat) =
    row 8 (fun l => ((w:Int) + (x l-y l)).toNat) := by
  apply Nat.sub_eq_of_eq_add
  rw [constant,row_add,row_add]
  exact row_ext fun i hi => by have := size i hi; omega

theorem diff_proj {x y : Nat → Int}
    (size : ∀ l, l < 8 → (x l).natAbs ≤ 144115188075855872 ∧
      (y l).natAbs ≤ 144115188075855872) :
    row 8 (fun l => shiftedRhs (x l)) + ones 8*bias -
      row 8 (fun l => shiftedRhs (y l)) =
    row 8 (fun l => ((bias:Int) + (x l-y l)).toNat) := by
  apply Nat.sub_eq_of_eq_add
  rw [constant,row_add,row_add]
  apply row_ext
  intro l hl
  have := size l hl
  norm_num [shiftedRhs,origin,bias]
  omega

end ConjectureLab.Pack18.Clip
