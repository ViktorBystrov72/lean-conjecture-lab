module

public import ConjectureLab.Pack18.Mesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exclusion by a partner tile

The separating axis may be from either tile. Each side of a propagation
step checks its own finite list of vertices. The only shared data are two
columns of lower support values. Both columns require kernel validation.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Angle Packed

noncomputable def X (p : Pose) := (D:ℝ)*p.x
noncomputable def Y (p : Pose) := (D:ℝ)*p.y
def InsideTable (K i : Nat) (s : Table) (source : Bool) (p : Pose) :=
  Enclosed (testTable K i s source).test (X p) (Y p)
def clearHigh (n x : Nat) := x &&& (ones n * (lim-1))
def Table.ordered (K : Nat) (s : Table) : Bool :=
  let n := lanes K
  ((top n + clearHigh n s.localBound - clearHigh n s.otherBound) &&& top n) == top n

theorem clear_eq (n x : Nat) : clearHigh n x = row n (Packed.get x) := by
  have h (i : Nat) (_ : i < n) : lim-1 < base := by decide
  rw [clearHigh,constant,mask_eq _ h]
  apply row_ext
  exact fun i _ => Nat.and_two_pow_sub_one_eq_mod _ 60

variable {K i j e z : Nat} {s : Table} {p q : Pose}

theorem Table.ordered_le (h : s.ordered K) (l : Nat) (hl : l < lanes K) :
    Packed.get s.otherBound l ≤ Packed.get s.localBound l := by
  have low (x k : Nat) (_ : k < lanes K) : Packed.get x k < flag :=
    lt_trans (Nat.mod_lt _ (by decide : 0 < lim)) (by decide : lim < flag)
  simp only [ordered,clear_eq,beq_iff_eq] at h
  exact test_sound (low _) (low _) h l hl

theorem pick_le (ht : s.ordered K) (he : e ≤ K) (hz : z < 4) (adjacent : adj i e ∨ adj j e) :
    s.pick false i (4*e+z) ≤ s.pick true j (4*e+z) := by
  have h := Table.ordered_le ht (4*e+z) (by unfold lanes; omega)
  simp only [adj,Bool.or_eq_true,beq_iff_eq] at adjacent
  simp only [Table.pick,Bool.false_eq_true,↓reduceIte,active]
  split <;> split <;> omega

theorem line_axes (hk : Level K) (he : e ≤ K) (hz : z < 4) (src : Bool) :
    (boundLine K i s src (4*e+z)).x = (orient src (nx K e z):ℝ) ∧
    (boundLine K i s src (4*e+z)).y = (orient src (ny K e z):ℝ) := by
  obtain ⟨a,b⟩ := good_axis hk he z
  simp only [Plane.x,Plane.y,boundLine,ax,ay,show (4*e+z)/4=e by omega,
    show (4*e+z)%4=z by omega]
  exact ⟨unshift (a.signed src),unshift (b.signed src)⟩

theorem target_bound (hk : Level K) (hi : i < K) (he : e ≤ K) (hz : z < 4)
    (ok : InsideTable K i s false p) :
    (Q K e:ℝ)*D*signed z (t K e) p.x p.y <
      (s.pick false i (4*e+z):ℝ)-origin+(Q K e:ℝ)*D*allowance K i e/2 := by
  have cert := Batch.sound (testTable_spec hk hi s false) ok (4*e+z) (by unfold lanes; omega)
  obtain ⟨cx,cy⟩ := line_axes (i:=i) (s:=s) hk he hz false
  rw [Plane.Strict,cx,cy] at cert
  simp only [orient,Bool.false_eq_true,↓reduceIte] at cert
  rw [project hk.1 he,X,Y,signed_scale] at cert
  have cap : (gain K i (4*e+z):ℝ) ≤ (Q K e:ℝ)*D*allowance K i e/2 := by
    unfold gain
    rw [show (4*e+z)/4=e by omega]
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (weight_le hi he)
  have off : (bias:ℝ) = 2*origin := by norm_num [bias,origin]
  simp only [Plane.c,boundLine,rhs,Bool.false_eq_true,↓reduceIte,Nat.cast_add] at cert
  linarith only [cap,cert,off]

theorem source_bound (hk : Level K) (hi : i < K) (he : e ≤ K) (hz : z < 4)
    (ok : InsideTable K i s true p) :
    (s.pick true i (4*e+z):ℝ)-origin <
      (Q K e:ℝ)*D*signed z (t K e) p.x p.y+(Q K e:ℝ)*D*allowance K i e/2 := by
  have cert := Batch.sound (testTable_spec hk hi s true) ok (4*e+z) (by unfold lanes; omega)
  obtain ⟨cx,cy⟩ := line_axes (i:=i) (s:=s) hk he hz true
  rw [Plane.Strict,cx,cy] at cert
  simp only [orient,↓reduceIte,Int.cast_neg,neg_mul,← neg_add] at cert
  rw [project hk.1 he,X,Y,signed_scale] at cert
  have cap : (gain K i (4*e+z):ℝ) ≤ (Q K e:ℝ)*D*allowance K i e/2 := by
    unfold gain
    rw [show (4*e+z)/4=e by omega]
    exact le_trans (Nat.cast_le.mpr (min_le_right _ _)) (weight_le hi he)
  have off : (bias:ℝ) = 2*origin := by norm_num [bias,origin]
  have ge : s.pick true i (4*e+z) ≤ 3*origin := by have := pick_lt s true i (4*e+z); omega
  simp only [Plane.c,boundLine,rhs,↓reduceIte,Nat.cast_add,Nat.cast_sub ge,
    Nat.cast_mul,Nat.cast_ofNat] at cert
  linarith only [cap,cert,off]

theorem pair_projection (hk : Level K) (ht : s.ordered K)
    (hi : i < K) (hj : j < K)
    (a : InsideTable K i s false p) (b : InsideTable K j s true q)
    (he : e ≤ K) (adjacent : adj i e ∨ adj j e) :
    Angle.norm (t K e) (p.x-q.x) (p.y-q.y) < (allowance K i e + allowance K j e)/2 := by
  obtain ⟨z,hz,eq⟩ := norm_signed (t K e) (p.x-q.x) (p.y-q.y)
  have choose : (s.pick false i (4*e+z):ℝ) ≤ (s.pick true j (4*e+z):ℝ) :=
    Nat.cast_le.mpr (pick_le ht he hz adjacent)
  have left := target_bound hk hi he hz a
  have right := source_bound hk hj he hz b
  rw [eq,signed_sub]
  apply lt_of_mul_lt_mul_left _ (mul_pos (qpos hk.1 e) Dpos).le
  linarith only [choose,left,right]

theorem pair_impossible (hk : Level K) (ht : s.ordered K)
    (hi : InBand K i p.t) (hj : InBand K j q.t)
    (a : InsideTable K i s false p) (b : InsideTable K j s true q)
    (dis : Disjoint p.openSquare q.openSquare) : False := by
  have bound := fun e => @pair_projection K i j e s p q hk ht hi.1 hj.1 a b
  rcases Pose.separate dis.symm with sep|sep
  · obtain ⟨e,h,le⟩ := endpoint_choice hj hi sep
    have he : e ≤ K := by
      have hj' := hj.1
      simp only [adj,Bool.or_eq_true,beq_iff_eq] at h
      omega
    have lt := bound e he (.inr h)
    rw [show allowance K j e = discountK K by simp [allowance,h]] at lt
    linarith only [le,lt]
  · rw [spread_comm] at sep
    obtain ⟨e,h,le⟩ := endpoint_choice hi hj sep
    have he : e ≤ K := by
      have hi' := hi.1
      simp only [adj,Bool.or_eq_true,beq_iff_eq] at h
      omega
    have lt := bound e he (.inl h)
    rw [show allowance K i e = discountK K by simp [allowance,h]] at lt
    exact le.not_gt lt

end ConjectureLab.Pack18.Clip
