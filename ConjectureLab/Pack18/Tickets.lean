module

public import ConjectureLab.Pack18.Span

/-! # From certified rows of polygons to a lower bound in one leaf -/
@[expose] public section
namespace ConjectureLab.Pack18.Guard
open Clip

structure Ticket where
  owner : Mark
  size : Nat
  cells : List Slab

def Ticket.valid (s : Input) (b : Ticket) := Enveloped s b.size b.owner b.cells

def Ticket.cloud (g : List Mirror) (b : Ticket) : Cloud :=
  ⟨b.owner,b.cells.map (fun a => projectBox g (Patch.ofSlab b.size a))⟩

def Tickets (s : Input) : List Ticket → Prop
  | [] => True
  | b::bs => b.valid s ∧ Tickets s bs

variable {L : ℝ} {s : Input} {a : Mark → Pose} {b : Ticket} {bs : List Ticket}

noncomputable def survey (h : Instance s L a) : Survey L where
  pose := a
  active i := s.used i
  fits i hi := (h.valid i hi).toFits
  apart := h.apart

theorem Ticket.seen (h : Instance s L a) (hb : b.valid s) (g : List Mirror) :
    Seen ((survey h).project g) (b.cloud g) := by
  obtain ⟨z,hz,ok⟩ := hb.holds L a h
  exact ⟨hb.used,_,List.mem_map.mpr ⟨z,hz,rfl⟩,
    project_ok g (h.valid _ hb.used).toFits (Patch.ofSlab_sound ok)⟩

theorem observed (h : Instance s L a) (d : Tickets s bs) (g : List Mirror) :
    Observed ((survey h).project g) (bs.map (Ticket.cloud g)) := by
  induction bs with
  | nil => simp [Observed]
  | cons b bs ih =>
    obtain ⟨hb,d⟩ := d
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hz
    · exact Ticket.seen h hb g
    · exact ih d x hz

structure RackEnd where
  last : Ticket
  vertical : List Ticket
  horizontal : List Ticket
  box : V
  levelX : Int
  levelY : Int
  probe : Int
  coupled : Bool

def RackEnd.valid (s : Input) (w : RackEnd) :=
  w.last.valid s ∧ Tickets s w.vertical ∧ Tickets s w.horizontal

def RackEnd.place (g : List Mirror) (w : RackEnd) : Station :=
  ⟨w.last.cloud g,w.vertical.map (Ticket.cloud g),w.horizontal.map (Ticket.cloud g),
    w.box,w.levelX,w.levelY,w.probe,w.coupled⟩

theorem RackEnd.seen {w : RackEnd} (h : Instance s L a) (d : w.valid s) (g : List Mirror) :
    (w.place g).SeenAt ((survey h).project g) :=
  ⟨Ticket.seen h d.1 g,observed h d.2.1 g,observed h d.2.2 g⟩

structure Witness where
  mirrors : List Mirror
  first : RackEnd
  last : RackEnd
  turned : Bool
  f : Ticket
  g : Ticket
  low : Int
  high : Int
  route : Route

def Witness.valid (s : Input) (w : Witness) :=
  w.first.valid s ∧ w.last.valid s ∧ w.f.valid s ∧ w.g.valid s

def Witness.span (w : Witness) : Span :=
  ⟨w.first.place w.mirrors,w.last.place (w.mirrors ++ opposite w.turned),w.turned,
    w.f.cloud w.mirrors,w.g.cloud w.mirrors,w.low,w.high,w.route⟩

theorem Survey.project_append (t : Survey L) (g j : List Mirror) :
    t.project (g++j) = (t.project g).project j := by
  unfold Survey.project
  congr 1
  funext i
  simp [projectPose,List.foldl_append]

theorem Witness.sound {w : Witness} (cert : w.valid s) (ok : w.span.check)
    (large : 4 < L) (h : Instance s L a) : H ≤ L := by
  have last := RackEnd.seen h cert.2.1 (w.mirrors ++ opposite w.turned)
  rw [Survey.project_append] at last
  exact Span.sound (t:=(survey h).project w.mirrors) large
    ⟨RackEnd.seen h cert.1 _,last,Ticket.seen h cert.2.2.1 _,Ticket.seen h cert.2.2.2 _⟩ ok

def Resolves (s : Input) : Prop := ∀ L a, 4 < L → Instance s L a → H ≤ L

theorem guarded {w : Witness} (cert : w.valid s) (ok : w.span.check) : Resolves s :=
  fun _ _ large h => Witness.sound cert ok large h

theorem empty_resolves (h : Impossible s) : Resolves s :=
  fun L a _ ha => (h L a ha).elim

theorem terminal {i : ClassId} (h : Resolves s)
    (occ : ∀ m : Mark, s.used m → m ∉ holes i) : Terminal i s.region := by
  intro L p large small sc cs
  exact small.not_ge (h L p large (scene_to_instance (small.trans window.2).le sc occ cs))

def Leaf (i : ClassId) (k : Nat) := Terminal i ((regions i).getD k [])

theorem leaf {i : ClassId} {cs : Region} (h : Resolves s)
    (occ : ∀ m : Mark, s.used m → m ∉ holes i) (ok : strong cs s.region) : Terminal i cs := by
  intro L p large small sc known
  exact terminal (i:=i) h occ L p large small sc (strong_sound ok known)

end ConjectureLab.Pack18.Guard
