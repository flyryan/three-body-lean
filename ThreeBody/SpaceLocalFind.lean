module

public import ThreeBody.SpaceLocalGate

/-! # A bounded, signed search for a physical query inside one accepted segment -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

variable {u : Target} {y₂ y₃ : ℚ} {w : Point} {i : Row Cell}

structure Choice where
  length : ℚ
  keep : ℕ
  growth : ℕ
  deriving Repr, DecidableEq

def Choice.config (v : Choice) (k : ℕ) : Config := ⟨k,v.keep,v.growth⟩

structure Segment where
  cfg : Config
  length : ℚ
  row : Row Jet

def Segment.Valid (g : Segment) (M : Masses) (e : ℝ) (f : ℝ → Phase) (k : ℕ) :=
  g.cfg.bits = k ∧ ∃ s : ℝ, Encloses M e f s g.cfg g.length g.row

structure Answer where
  left : ℚ
  right : ℚ
  state : Point

def testAt (g : Segment) (u : Target) (ε l h : ℚ) : Option Answer :=
  (inspect g.cfg g.row u ε l h).map (fun p => ⟨l,h,p⟩)

def next (g : Segment) (u : Target) (l h : ℚ) : ℚ × ℚ :=
  let mid := (l+h)/2
  let r := clockValue g.cfg g.row u mid
  let d := clockError g.cfg g.row u
  if |r| ≤ d then ((3*l+h)/4,(l+3*h)/4) else
  if (g.length < 0) = (r < 0) then (l,mid) else (mid,h)

/-- No assertion about a proposed bracket is trusted. Only the final two
endpoint inequalities and the position error calculation prove the answer. -/
def bisect (g : Segment) (u : Target) (n : ℕ) :=
  n.fold (fun _ _ (r : ℚ × ℚ) => next g u r.1 r.2) (0,1)

def possible (g : Segment) (u : Target) := straddles g.cfg g.row u 0 1

def query (g : Segment) (u : Target) (ε : ℚ) (n : ℕ) : Option Answer :=
  if possible g u then
    let w := bisect g u n
    testAt g u ε w.1 w.2
  else none

variable {g : Segment} {v : Answer}

def Good (v : Answer) (M : Masses) (e : ℝ) (f : ℝ → Phase) (T : ℝ) (ε y₂ y₃ : ℚ) :=
  T ∈ lifetime M e f ∧ ‖orbit M e f T - Search.realize (v.state.positions y₂ y₃)‖ < (ε:ℝ)

theorem testAt_ok (H : Run M e f) (hg : g.Valid M e f k) (hu : u.Covers T)
    (hw : Search.FractionsAt M k y₂ y₃)
    (hy : testAt g u ε l h = some v) : Good v M e f T ε y₂ y₃ := by
  obtain ⟨rfl,s,hv⟩ := hg
  obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
  exact hv.hit H hu hw hp

theorem query_ok (H : Run M e f) (hg : g.Valid M e f k) (hu : u.Covers T)
    (hw : Search.FractionsAt M k y₂ y₃)
    (hy : query g u ε n = some v) : Good v M e f T ε y₂ y₃ := by
  unfold query at hy
  split at hy
  · exact testAt_ok H hg hu hw hy
  contradiction

end Local

end ThreeBody.Space
