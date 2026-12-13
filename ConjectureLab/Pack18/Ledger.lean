module

public import ConjectureLab.Pack18.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Soundness of a row of angular cells

The invariant is existential: the real pose of an occupied mark belongs to
at least one surviving cell. Adjacent intervals share their boundary.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

abbrev Row := List Poly
abbrev Book := List Row

structure Edit where
  index : Nat
  codes : List Nat

abbrev Op := Nat → Poly → Nat → Option Poly

def Contains (K : Nat) (p : Pose) (r : Row) :=
  ∃ i ps, InBand K i p.t ∧ r[i]? = some ps ∧ Bound p ps

def Describes (s : Input) (K : Nat) (a : Mark → Pose) (b : Book) :=
  ∀ m : Mark, s.used m → ∃ r, b[m.val]? = some r ∧ Contains K (a m) r

def emptyBook (K : Nat) : Book := List.replicate 21 ((List.range K).map (initial K))

def amend (f : Op) : Nat → Row → List Edit → Option Row
  | _,r,[] => some r
  | _,[],_::_ => none
  | k,p::r,e::es =>
    if k=e.index then
      (chain (f k) p e.codes).bind fun q =>
        (amend f (k+1) r es).map (q :: ·)
    else (amend f (k+1) r (e::es)).map (p :: ·)

def certify (K : Nat) (v : Table) : Nat → Row → Bool
  | _, [] => true
  | i, p::r => (p.isEmpty || cycle (testTable K i v true).test p) && certify K v (i+1) r

variable {K i k : Nat} {a : Mark → Pose} {m : Mark} {s : Input} {L : ℝ}
  {f : Op} {b : Book} {r r' : Row} {p : Pose} {ps : Poly} {es : List Edit} {v : Table}

theorem emptyBook_sound (h : Instance s L a) (hk : Level K) :
    Describes s K a (emptyBook K) := by
  intro m hm
  obtain ⟨j,u⟩ := in_some_band hk.1 (h.valid m hm).chart
  refine ⟨(List.range K).map (initial K),?_,j,initial K j,u,?_,initial_sound h hm u⟩
  · simp only [emptyBook,List.getElem?_replicate,m.isLt,↓reduceIte]
  · rw [List.getElem?_map,List.getElem?_range u.1]
    rfl

theorem amend_cell (hf : ∀ l, InBand K l p.t → Preserves (f l) p)
    (ok : amend f k r es = some r') (hi : InBand K (k+i) p.t)
    (cell : r[i]? = some ps) (hp : Bound p ps) :
    ∃ qs, r'[i]? = some qs ∧ Bound p qs := by
  induction r generalizing k i r' es with
  | nil => simp at cell
  | cons x xs ih =>
    cases es with
    | nil =>
      simp only [amend,Option.some.injEq] at ok
      exact ⟨ps,ok ▸ cell,hp⟩
    | cons e es =>
      rw [amend] at ok
      split at ok
      · obtain ⟨q,hq,ok⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp ok
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero,Option.some.injEq] at cell
          subst x
          exact ⟨q,rfl,chain_sound (hf k hi) hp hq⟩
        | succ i =>
          rw [List.getElem?_cons_succ]
          exact ih hy (i:=i) (by rwa [show k+1+i=k+(i+1) by omega]) cell
      · obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp ok
        cases i with
        | zero => exact ⟨ps,cell,hp⟩
        | succ i =>
          rw [List.getElem?_cons_succ]
          exact ih hy (i:=i) (by rwa [show k+1+i=k+(i+1) by omega]) cell

theorem amend_sound (hf : ∀ l, InBand K l p.t → Preserves (f l) p)
    (h : Contains K p r) (ok : amend f 0 r es = some r') : Contains K p r' := by
  obtain ⟨j,u,hj,cell,hu⟩ := h
  obtain ⟨w,h1,h2⟩ := amend_cell hf ok (i:=j) (by simpa using hj) cell hu
  exact ⟨j,w,hj,h1,h2⟩

theorem certify_cell (ok : certify K v k r) (cell : r[i]? = some ps) (hp : Bound p ps) :
    InsideTable K (k+i) v true p := by
  induction r generalizing k i with
  | nil => simp at cell
  | cons x xs ih =>
    rw [certify,Bool.and_eq_true,Bool.or_eq_true] at ok
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at cell
      subst x
      rcases ok.1 with eq|good
      · exact False.elim (hp.1 (List.isEmpty_iff.mp eq))
      · exact cycle_sound good hp.2
    | succ i =>
      rw [show k+i.succ=k+1+i by omega]
      exact ih ok.2 cell

theorem certify_sound (ord : v.ordered K) (ok : certify K v 0 r) (h : Contains K p r) :
    Supported K v p := by
  obtain ⟨j,u,hj,cell,hu⟩ := h
  exact ⟨ord,j,hj,by simpa using certify_cell ok cell hu⟩

def changeRow (b : Book) (m : Mark) (f : Op) (es : List Edit) : Option Book :=
  b[m.val]?.bind fun row => (amend f 0 row es).map (b.set m.val)

theorem changeRow_sound {b' : Book} (h : Describes s K a b)
    (hf : s.used m → ∀ l, InBand K l (a m).t → Preserves (f l) (a m))
    (ok : changeRow b m f es = some b') : Describes s K a b' := by
  obtain ⟨u,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨w,update,rfl⟩ := Option.map_eq_some_iff.mp ok
  intro j hj
  obtain ⟨z,hz,pose⟩ := h j hj
  by_cases same : m=j
  · subst j
    rw [read] at hz
    cases hz
    have size := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨w,List.getElem?_set_self size,amend_sound (hf hj) pose update⟩
  · exact ⟨z,by rwa [List.getElem?_set_ne (fun h => same (Fin.ext h))],pose⟩

def splitRow : Row → Row
  | [] => []
  | p::r => p::p::splitRow r

theorem splitRow_get (h : r[i]? = some ps) :
    (splitRow r)[2*i]? = some ps ∧ (splitRow r)[2*i+1]? = some ps := by
  induction r generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨h,h⟩
    | succ i =>
      rw [splitRow,show 2*i.succ=2*i+2 by omega]
      simpa only [List.getElem?_cons_succ] using ih (i:=i) h

theorem refine_band {w : ℝ} (h : InBand K i w) :
    InBand (2*K) (2*i) w ∨ InBand (2*K) (2*i+1) w := by
  have hk := Nat.zero_lt_of_lt h.1
  have hi := h.1
  have double (j : Nat) : t (2*K) (2*j) = t K j := by
    unfold t
    push_cast
    field_simp
  rcases le_total w (t (2*K) (2*i+1)) with u|u
  · exact .inl ⟨by omega,by rw [double]; exact h.2.1,u⟩
  · exact .inr ⟨by omega,u,by rw [show 2*i+1+1=2*(i+1) by omega,double]; exact h.2.2⟩

theorem splitBook_sound (h : Describes s K a b) : Describes s (2*K) a (b.map splitRow) := by
  intro m hm
  obtain ⟨u,r,idx,q,band,read,good⟩ := h m hm
  refine ⟨splitRow u,by rw [List.getElem?_map,r]; rfl,?_⟩
  rcases refine_band band with hi|hi
  · exact ⟨_,q,hi,(splitRow_get read).1,good⟩
  · exact ⟨_,q,hi,(splitRow_get read).2,good⟩

end ConjectureLab.Pack18.Clip
