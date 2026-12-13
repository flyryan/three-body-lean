module

public import ThreeBody.SpaceLocalStep
public import ThreeBody.SpaceArithCircuitPrice
public import ThreeBody.SpaceArithCircuitProposal

/-! # Taylor proposals with an independent acceptance test -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

variable {C : Config} {a : Row Cell} {p : Params Cell} {L : ℚ} {b : Row Jet}
    {f : ℝ → Sphere} {X : Sphere}

/-- The proposer is free to round. It never participates in the implication
from acceptance to an enclosure of the differential-equation solution. -/
def coarse (k : ℕ) : Ops ℤ :=
  ⟨fun q => ⌊q * 2^k⌋,(·+·),(·-·),fun x y : ℤ => (x*y) >>> k⟩

def grow (c : Circuit.Plan) (A : Ops ℤ) (p : Params ℤ) (a : Row ℤ)
    (L : ℚ) (n : ℕ) (t : Circuit.Stage ℤ) : Circuit.Stage ℤ :=
  let z := t.state.getD n a
  let h := Circuit.sweep A p (output z) n t.history c.instructions
  let R := c.outputRow A h n
  let next := mapRow (fun y => y * L.num / (L.den * (n+1:ℕ) : ℤ)) R
  ⟨h,t.state.push next⟩

@[noinline] def predict (c : Circuit.Plan) (C : Config) (p : Params Cell)
    (a : Row Cell) (L : ℚ) : Row Jet :=
  let A := coarse C.bits
  let v := mapRow Cell.mid a
  let u := mapParams Cell.mid p
  let F := (C.keep-1).fold (fun n _ => grow c A u v L n) (Circuit.first v)
  let w := F.state.toList
  input (fun i => ⟨w.map (fun q => output q i),0⟩)

def largest (f : Coord → ℕ) := Circuit.coordinates.foldl (fun a i => max a (f i)) 0

/-- A single common radius is often enough. This is a proposal only. -/
@[noinline] def budget (C : Config) (p : Params Cell) (a : Row Cell)
    (L : ℚ) (v : Row Jet) : ℕ :=
  let f := calculate C p L v
  let d := largest fun i => defect (output v i) (output f i)
  let b := largest fun i => (output a i).rad
  max (b + 1) (1 + (8*d)/C.growth)

def inflate (r : ℕ) (v : Row Jet) := mapRow (fun j => {j with rad := r}) v

def propose (c : Circuit.Plan) (C : Config) (p : Params Cell) (a : Row Cell)
    (L : ℚ) : Row Jet :=
  let v := predict c C p a L
  inflate (budget C p a L v) v

def screen (C : Config) (p : Params Cell) (a : Row Cell)
    (L : ℚ) (v : Row Jet) : Option (Row Jet) :=
  if check C p a L v then some v else none

def attempt (c : Circuit.Plan) (C : Config) (p : Params Cell) (a : Row Cell)
    (L : ℚ) : Option (Row Jet) :=
  screen C p a L (propose c C p a L)

variable {c : Circuit.Plan}

theorem accept_ok {v : Row Jet} (h : screen C p a L v = some b) :
    check C p a L b = true := by
  unfold screen at h
  split at h
  next he => cases h; exact he
  contradiction

theorem attempt_ok (h : attempt c C p a L = some b) : check C p a L b = true :=
  accept_ok h

theorem advance_ok (hf : ∀ u, HasDerivAt f (sphereField M e (f u)) u)
    (hp : Represents (Member C.bits) p M e t)
    (ha : Tracks (Member C.bits) (output a) (f s))
    (h : attempt c C p a L = some b) :
    Tracks (Member C.bits) (output (endpoint C b)) (f (s + L)) :=
  valid_end hf hp ha (attempt_ok h)

end Local

end ThreeBody.Space
