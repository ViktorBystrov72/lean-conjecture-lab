module

public import ConjectureLab.Pack18.Index
public import ConjectureLab.Pack18.Envelope

/-! # Angular rows which no longer store empty cells -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

inductive Cells where
  | nil
  | cons (index : Nat) (poly : Poly) (rest : Cells)
  deriving Inhabited

namespace Cells

def Holds (K : Nat) (p : Pose) : Cells → Prop
  | .nil => False
  | .cons i ps r => (InBand K i p.t ∧ Bound p ps) ∨ Holds K p r

def liftRow : Nat → Row → Cells
  | _, [] => .nil
  | i, ps::r => .cons i ps (liftRow (i+1) r)

def grow : Cells → Cells
  | .nil => .nil
  | .cons i ps r => .cons (2*i) ps (.cons (2*i+1) ps r.grow)

def put (i : Nat) (ps : Poly) (r : Cells) :=
  if ps.isEmpty then r else .cons i ps r

def change (f : Op) : Cells → List Edit → Option Cells
  | r, [] => some r
  | .nil, _::_ => none
  | .cons i ps r, e::es =>
    if Nat.beq i e.index then
      match chain (f i) ps e.codes with
      | none => none
      | some qs => (change f r es).map (put i qs)
    else (change f r (e::es)).map (.cons i ps)

def scan (c : Cache) (v : Table) : Cells → Bool
  | .nil => true
  | .cons i ps r => Fast.cycle (c.batch i v true) ps && scan c v r

def boxes (K : Nat) : Nat → Cells → List Slab → Bool
  | _,.nil,_ => true
  | 0,.cons _ _ _,_ => false
  | _+1,.cons _ _ _,[] => false
  | n+1,.cons i ps r, b::bs =>
    if Nat.blt i b.hi then
      Nat.ble b.lo i && Nat.ble b.hi K && cycle b.rect.accept ps && boxes K n r (b::bs)
    else boxes K n (.cons i ps r) bs

variable {K i k : Nat} {r r' : Cells} {p : Pose} {ps : Poly} {es : List Edit}
  {f : Op} {v : Table} {c : Cache} {bs : List Slab}

theorem of_row {xs : Row} (a : InBand K (k+i) p.t) (h : xs[i]? = some ps)
    (b : Bound p ps) : (liftRow k xs).Holds K p := by
  induction xs generalizing i k with
  | nil => simp at h
  | cons y ys ih =>
    rw [liftRow,Holds]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      exact .inl ⟨a,h.symm ▸ b⟩
    | succ j => exact .inr (ih (i:=j) (k:=k+1) (by rw [show k+1+j=k+j.succ by omega]; exact a) h)

theorem grow_ok (h : r.Holds K p) : r.grow.Holds (2*K) p := by
  induction r with
  | nil => exact h
  | cons i ps r ih =>
    rw [grow,Holds,Holds]
    rcases h with ⟨b,d⟩|t
    · rcases refine_band b with l|u
      · exact .inl ⟨l,d⟩
      · exact .inr (.inl ⟨u,d⟩)
    · exact .inr (.inr (ih t))

theorem change_ok (hf : ∀ i, InBand K i p.t → Preserves (f i) p)
    (h : r.Holds K p) (run : change f r es = some r') : r'.Holds K p := by
  induction r generalizing r' es with
  | nil => exact False.elim h
  | cons i ps r ih =>
    cases es with
    | nil =>
      rw [change,Option.some.injEq] at run
      exact run ▸ h
    | cons e es =>
      rw [change] at run
      split at run
      · cases act : chain (f i) ps e.codes with
        | none => simp [act] at run
        | some q =>
          rw [act] at run
          obtain ⟨z,rest,rfl⟩ := Option.map_eq_some_iff.mp run
          rcases h with ⟨hi,b⟩|t
          · have hb := chain_sound (hf _ hi) b act
            simp only [put,List.isEmpty_iff,hb.1,↓reduceIte,Holds]
            exact .inl ⟨hi,hb⟩
          · have good := ih t rest
            unfold put
            split
            · exact good
            · exact Or.inr good
      · obtain ⟨z,rest,rfl⟩ := Option.map_eq_some_iff.mp run
        exact Or.imp id (fun u => ih u rest) h

theorem scan_ok (hc : c.Matches K) (ok : scan c v r) (h : r.Holds K p) :
    ∃ i, InBand K i p.t ∧ InsideTable K i v true p := by
  induction r with
  | nil => exact False.elim h
  | cons i ps r ih =>
    rw [scan,Bool.and_eq_true] at ok
    rcases h with ⟨hi,b⟩|t
    · have good := ok.1
      rw [Fast.cycle_eq,Cache.batch_eq hc hi.1] at good
      exact ⟨i,hi,cycle_sound good b.2⟩
    · exact ih ok.2 t

theorem boxes_ok {n : Nat} (ok : boxes K n r bs) (h : r.Holds K p) :
    ∃ b ∈ bs, b.holds K p := by
  induction n generalizing r bs with
  | zero => cases r <;> simp [boxes,Holds] at h ok
  | succ n ih =>
    cases r with
    | nil => exact False.elim h
    | cons i ps r =>
      cases bs with
      | nil => simp [boxes] at ok
      | cons b bs =>
        rw [boxes] at ok
        split at ok
        · rename_i high
          simp only [Bool.and_eq_true,Nat.ble_eq] at ok
          rcases h with ⟨hi,bound⟩|t
          · have ub := Nat.blt_eq.mp high
            have lb := ok.1.1.1
            have hk := Nat.zero_lt_of_lt hi.1
            exact ⟨b,List.mem_cons_self,lb.trans_lt ub,ok.1.1.2,
              ⟨(tle hk lb).trans hi.2.1,hi.2.2.trans (tle hk ub)⟩,
              Rect.sound (cycle_sound ok.1.2 bound.2)⟩
          · exact ih ok.2 t
        · obtain ⟨a,ha,z⟩ := ih ok h
          exact ⟨a,List.mem_cons_of_mem _ ha,z⟩

end Cells
end ConjectureLab.Pack18.Clip
