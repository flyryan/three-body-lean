module

public import ThreeBody.SpatialNumbers
public import ThreeBody.SpaceArithCircuitProposal
public import ThreeBody.SpatialPacket

/-! # From transformed inputs directly to position certificates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

structure Request where
  initial : Initial
  time : Number
  second : Number
  third : Number

def Request.weights (r : Request) : Weights :=
  fun k => (approx r.second.data r.second.readable k,approx r.third.data r.third.readable k)

def Request.rows (r : Request) (c : Circuit.Plan) : ℕ → Search.Prefix :=
  r.initial.source c r.time

def Request.upTo (r : Request) (ε : ℚ) (limit : ℕ) : Option Packet :=
  let c := Circuit.prepared
  tryUpTo (r.rows c) r.weights ε limit

def Request.Succeeds (r : Request) (ε : ℚ) : Prop :=
  WillHit (r.rows Circuit.prepared) r.weights ε

def Request.answer (r : Request) (ε : ℚ) (h : r.Succeeds ε) : Packet :=
  (seek (r.rows Circuit.prepared) r.weights ε h 0 (Nat.zero_le _)).val

structure RepresentsFlight (r : Request) (M : Masses) (X V : Triple3)
    (i : Choices) (T : ℝ) : Prop where
  chart : Covers i X
  initial : Describes r.initial.input M (M.energyOf X V) (width M (M.energyOf X V))
    (pack (prepare M X V i) 0)
  time : Rep r.time.data T
  second : Rep r.second.data (M.m₂ / M.total)
  third : Rep r.third.data (M.m₃ / M.total)

variable {r : Request} {M : Masses} {X V : Triple3} {i : Choices} {T : ℝ}

theorem RepresentsFlight.weights (h : RepresentsFlight r M X V i T) :
    Reliable r.weights M :=
  fun k => ⟨h.second.accurate _ k,h.third.accurate _ k⟩

theorem RepresentsFlight.rows (h : RepresentsFlight r M X V i T) (c : Circuit.Plan) :
    Supply (r.rows c) (expansion M X V i) T :=
  Initial.source_ok h.initial h.time c

theorem Request.answer_spec {ε : ℚ} (h : r.Succeeds ε) :
    tryLevel (r.rows Circuit.prepared) r.weights ε (Nat.find h) =
      some (r.answer ε h) :=
  (seek (r.rows Circuit.prepared) r.weights ε h 0 (Nat.zero_le _)).property

end ThreeBody.Space.Enclosures
