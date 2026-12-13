module

public import ConjectureLab.Pack18.ProjectMark

/-! # Checked local constraints using one packed operation per column -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip
open Packed

def Octet.nearest (o : Octet) (m j : Mark) (z : Nat) : Batch :=
  let u := o.pick z
  ⟨ones 8,top 8,o.a+ones 8*offset-u.a,o.b+ones 8*offset-u.b,
    o.proj j+ones 8*bias-u.proj m⟩

def Octet.avoid (o : Octet) (K i : Nat) (j : Mark) : Batch :=
  ⟨ones 8,top 8,o.a,o.b,o.proj j + ones 8*origin + radii K i⟩

variable {K i z : Nat} {mat : Matrix}

theorem nearest_eq (hm : mat.Matches K) (hk : Level K) (hi : i < K)
    (m j : Mark) (hz : z < 4) :
    (mat.octet i).nearest m j z = Raw.batch (near K i m j z) := by
  have h := Matrix.octet_exact hm hk hi j
  have g := Matrix.pick_exact hm hk hi hz m
  have x (l : Nat) (hl : l < 8) :
      -(offset:Int) ≤ nx K (i+l/4) (l%4) ∧ -(offset:Int) ≤ nx K (i+l/4) z ∧
      nx K (i+l/4) z ≤ offset + nx K (i+l/4) (l%4) := by
    have u := (axes_size hk (show i+l/4 ≤ K by omega) (l%4)).1
    have v := (axes_size hk (show i+l/4 ≤ K by omega) z).1
    norm_num [offset]; omega
  have y (l : Nat) (hl : l < 8) :
      -(offset:Int) ≤ ny K (i+l/4) (l%4) ∧ -(offset:Int) ≤ ny K (i+l/4) z ∧
      ny K (i+l/4) z ≤ offset + ny K (i+l/4) (l%4) := by
    have u := (axes_size hk (show i+l/4 ≤ K by omega) (l%4)).2
    have v := (axes_size hk (show i+l/4 ≤ K by omega) z).2
    norm_num [offset]; omega
  rw [Octet.nearest]
  rw [proj_eq hk hi j (fun l => l%4) h,proj_eq hk hi m (fun _ => z) g,h.a,h.b,g.a,g.b]
  simp only [Raw.batch,Batch.make,Batch.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · exact diff_eq (w:=offset) (x:=fun l => nx K (i+l/4) (l%4))
      (y:=fun l => nx K (i+l/4) z) x
  · exact diff_eq (w:=offset) (x:=fun l => ny K (i+l/4) (l%4))
      (y:=fun l => ny K (i+l/4) z) y
  · exact diff_proj (x:=fun l => (atMark K (i+l/4) (l%4) j).k)
      (y:=fun l => (atMark K (i+l/4) z m).k)
      fun l hl => ⟨at_size hk (by omega) _ _,at_size hk (by omega) _ _⟩

theorem avoid_eq (hm : mat.Matches K) (hk : Level K) (hi : i < K) (j : Mark) :
    (mat.octet i).avoid K i j = Raw.batch (other K i j) := by
  have h := Matrix.octet_exact hm hk hi j
  rw [Octet.avoid,proj_eq hk hi j (fun l => l%4) h,h.a,h.b,constant,row_add,radii_eq,row_add]
  simp only [Raw.batch,Batch.make,Batch.mk.injEq,true_and]
  refine ⟨rfl,rfl,?_⟩
  apply row_ext
  intro l hl
  have a := at_size hk (show i+l/4 ≤ K by omega) (l%4) j
  norm_num [other,Raw.line,Raw.raise,shiftedRhs,origin,bias]
  omega

def Matrix.localStep (mat : Matrix) (s : Input) (K : Nat) (m : Mark)
    (i : Nat) (ps : Poly) (c : Nat) : Option Poly :=
  let z := Code.arg c
  let o := mat.octet i
  match Code.op c with
  | 4 => remove ps c (o.nearest m (Code.label (z/4)) (z%4)).test
  | 5 =>
    let j := Code.label z
    if s.used j && m != j then remove ps c (o.avoid K i j).test else none
  | _ => step s K i m ps c

theorem Matrix.localStep_eq (hm : mat.Matches K) (hk : Level K) (hi : i < K)
    (s : Input) (m : Mark) (ps : Poly) (c : Nat) :
    mat.localStep s K m i ps c = step s K i m ps c := by
  rw [Matrix.localStep]
  dsimp only
  split
  · rename_i h
    simp only [step,h,forbid,near_valid hk hi,↓reduceIte,nearest_eq hm hk hi _ _
      (Nat.mod_lt _ (show 0<4 by decide))]
  · rename_i h
    simp only [step,h,forbid,other_valid hk hi,↓reduceIte,avoid_eq hm hk hi]
  · rfl

theorem fastLocalRow (s : Input) (K : Nat) (mat : Matrix) (hm : mat.Matches K)
    (m : Mark) (r : Row) (d : Certified s K m r)
    (es : List Edit) (r' : Row) (run : amend (mat.localStep s K m) 0 r es = some r') :
    Certified s K m r' := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  apply amend_sound _ (d.holds L a h) run
  intro i hi x y c hx ok
  rw [Matrix.localStep_eq hm d.grid hi.1] at ok
  exact step_sound h d.used hi hx ok

end ConjectureLab.Pack18.Clip
