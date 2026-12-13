module

public import ConjectureLab.Pack18.Poly

/-!
# Semantics of local clipping instructions

A mask can omit some occupied marks. Such certificates apply unchanged in
every larger scene with the same inequalities on the indicated poses.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

structure Input where
  mask : Nat
  region : Region

def Input.used (s : Input) (i : Mark) := s.mask.testBit i

structure Instance (s : Input) (L : ℝ) (a : Mark → Pose) : Prop where
  small : L ≤ U
  valid : ∀ i : Mark, s.used i → Owns L (a i) i
  apart : ∀ i : Mark, s.used i → ∀ j : Mark, s.used j → i ≠ j →
    Disjoint (a i).openSquare (a j).openSquare
  cuts : Satisfies a s.region

def step (s : Input) (K i : Nat) (m : Mark) (ps : Poly) (c : Nat) : Option Poly :=
  let z := Code.arg c
  match Code.op c with
  | 0 => restrict ps c (side K i z)
  | 1 => restrict ps c (own K i m z)
  | 2 => (s.region[z]?).bind fun d => (coord m d).bind (restrict ps c)
  | 3 => (s.region[z]?).bind fun d => if misses K i m d then some [] else none
  | 4 => forbid ps c (near K i m (Code.label (z/4)) (z%4))
  | 5 =>
    let j := Code.label z
    if s.used j && m != j then forbid ps c (other K i j) else none
  | _ => none

variable {s : Input} {K i : Nat} {a : Mark → Pose} {L : ℝ} {m : Mark}
  {ps qs : Poly} {c : Nat}

theorem step_sound (h : Instance s L a) (hm : s.used m) (hi : InBand K i (a m).t)
    (b : Bound (a m) ps) (ok : step s K i m ps c = some qs) : Bound (a m) qs := by
  have owns := h.valid m hm
  unfold step at ok
  dsimp only at ok
  split at ok
  · exact restrict_sound b (side_ok h.small hi owns.toFits _) ok
  · exact restrict_sound b (own_ok hi owns _) ok
  · obtain ⟨d,dd,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,hr,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact restrict_sound b (coord_ok hr (h.cuts d (List.mem_of_getElem? dd))) ok
  · obtain ⟨d,dd,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · exact False.elim (misses_ok hi ‹_› (h.cuts d (List.mem_of_getElem? dd)))
    · contradiction
  · exact forbid_sound b (near_impossible hi owns) ok
  · split at ok
    · rename_i check
      obtain ⟨used,ne⟩ := Bool.and_eq_true_iff.mp check
      have diff := bne_iff_ne.mp ne
      exact forbid_sound b (other_impossible hi (h.valid _ used) (h.apart m hm _ used diff)) ok
    · contradiction
  · contradiction

def chain (f : Poly → Nat → Option Poly) : Poly → List Nat → Option Poly
  | p, [] => some p
  | p, v::vs => (f p v).bind fun q => chain f q vs

def Preserves (f : Poly → Nat → Option Poly) (p : Pose) :=
  ∀ {x y : Poly} {c : Nat}, Bound p x → f x c = some y → Bound p y

theorem chain_sound {f : Poly → Nat → Option Poly} {p : Pose} {cs : List Nat}
    (sound : Preserves f p) (b : Bound p ps) (ok : chain f ps cs = some qs) : Bound p qs := by
  induction cs generalizing ps with
  | nil =>
    simp only [chain,Option.some.injEq] at ok
    exact ok ▸ b
  | cons c cs ih =>
    rw [chain] at ok
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (sound b hq) h

def packet (K i : Nat) (v : Table) (ps : Poly) (c : Nat) : Option Poly :=
  remove ps c (testTable K i v false).test

def Supported (K : Nat) (v : Table) (q : Pose) :=
  v.ordered K ∧ ∃ j, InBand K j q.t ∧ InsideTable K j v true q

theorem packet_sound {v : Table} {p q : Pose} (hk : Level K) (hi : InBand K i p.t)
    (hv : Supported K v q) (dis : Disjoint p.openSquare q.openSquare) :
    Preserves (packet K i v) p := by
  obtain ⟨ord,j,hj,b⟩ := hv
  intro x y c hx hc
  exact remove_sound hx (fun h => pair_impossible hk ord hi hj h b dis) hc

def start (K i : Nat) : Poly :=
  [(side K i 0).line,(side K i 1).line,(side K i 2).line,(side K i 3).line]

def initial (K i : Nat) : Poly :=
  if (List.range 4).all (fun z => (side K i z).valid) then start K i
  else [⟨offset,offset,bias⟩]

theorem initial_sound (h : Instance s L a) (hm : s.used m) (hi : InBand K i (a m).t) :
    Bound (a m) (initial K i) := by
  unfold initial
  split
  · rename_i valid
    have f (z : Nat) (hz : z < 4) :
        (side K i z).line.Holds (X (a m)) (Y (a m)) :=
      Raw.sound (List.all_eq_true.mp valid _ (List.mem_range.mpr hz))
        (side_ok h.small hi (h.valid m hm).toFits z)
    refine ⟨List.cons_ne_nil _ _,?_⟩
    intro l hl
    simp only [start,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl
    · exact f 0 (by decide)
    · exact f 1 (by decide)
    · exact f 2 (by decide)
    · exact f 3 (by decide)
  · simp [Bound,Plane.Holds,Plane.x,Plane.y,Plane.c]

end ConjectureLab.Pack18.Clip
