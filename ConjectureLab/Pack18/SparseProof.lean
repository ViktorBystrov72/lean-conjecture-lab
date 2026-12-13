module

public import ConjectureLab.Pack18.Sparse

/-! # Kernel proof steps for the sparse representation -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip.Cells

structure Certified (s : Input) (K : Nat) (m : Mark) (r : Cells) : Prop where
  grid : Level K
  used : s.used m
  holds : ∀ L a, Instance s L a → r.Holds K (a m)

def first (K : Nat) := liftRow 0 (initialRow K)

theorem beginCells (s : Input) (K : Nat) (m : Mark) (ok : ready s K m) :
    Certified s K m (first K) := by
  have a := beginRow s K m ok
  refine ⟨a.grid,a.used,?_⟩
  intro L p h
  obtain ⟨i,ps,hi,read,hp⟩ := a.holds L p h
  exact of_row (by simpa using hi) read hp

theorem refine (s : Input) (K : Nat) (m : Mark) (r : Cells) (d : Certified s K m r)
    (hi : Nat.ble (2*K) 2048) : Certified s (2*K) m r.grow :=
  ⟨⟨Nat.mul_pos (by decide) d.grid.1,Nat.ble_eq.mp hi⟩,d.used,fun _ _ h => grow_ok (d.holds _ _ h)⟩

theorem update (s : Input) (K : Nat) (c : Cache) (hc : c.Matches K) (m : Mark) (r : Cells)
    (d : Certified s K m r) (es : List Edit) (z : Cells)
    (ok : change (Fast.localOp c.mat s K m) r es = some z) : Certified s K m z := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  apply change_ok _ (d.holds _ _ h) ok
  intro i hi ps qs code hp act
  rw [Fast.localOp_eq,Matrix.localStep_eq hc.1 d.grid hi.1] at act
  exact step_sound h d.used hi hp act

theorem publish (s : Input) (K : Nat) (c : Cache) (hc : c.Matches K) (m : Mark) (r : Cells)
    (d : Certified s K m r) (v : Table) (ok : c.ordered v && scan c v r) : Exported s K m v := by
  rw [Bool.and_eq_true,Cache.ordered_eq hc] at ok
  exact ⟨d.used,fun L a h => ⟨ok.1,scan_ok hc ok.2 (d.holds L a h)⟩⟩

def pair (c : Cache) (v : Table) (i : Nat) (ps : Poly) (code : Nat) :=
  Fast.remove ps code (c.batch i v false)

theorem transfer (s : Input) (K : Nat) (c : Cache) (hc : c.Matches K) (m : Mark) (r : Cells)
    (d : Certified s K m r) (j : Mark) (v : Table) (supply : Exported s K j v) (ne : (m != j) = true)
    (es : List Edit) (z : Cells) (ok : change (pair c v) r es = some z) : Certified s K m z := by
  refine ⟨d.grid,d.used,?_⟩
  intro L a h
  have dis := h.apart m d.used j supply.used (bne_iff_ne.mp ne)
  apply change_ok _ (d.holds _ _ h) ok
  intro i hi ps qs code hp act
  rw [pair,Fast.remove_eq,Cache.batch_eq hc hi.1] at act
  exact packet_sound d.grid hi (supply.holds L a h) dis hp act

theorem contradiction (s : Input) (K : Nat) (m : Mark)
    (d : Certified s K m .nil) : Impossible s := fun L p h => d.holds L p h

theorem enclose (s : Input) (K : Nat) (m : Mark) (r : Cells) (d : Certified s K m r)
    (bs : List Slab) (ok : boxes K (K+bs.length) r bs) : Enveloped s K m bs :=
  ⟨d.used,fun L p h => boxes_ok ok (d.holds L p h)⟩

end ConjectureLab.Pack18.Clip.Cells
