module

public import ThreeBody.SpaceReadOffset

/-! # A single precision and a bounded number of halvings from Cartesian inputs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

open Search
variable {b : Box} {ε : ℚ} {X V : Triple3} {i : Choices}
  {req : Enclosures.Request} {pr : Search.Prefix} {packet : Packet}

/-- A refusal at an insufficient working precision leaves the caller free
to increase precision without changing the order or the search window. -/
@[noinline] def tryPrefix (c : Circuit.Plan) (req : Enclosures.Request) (m k n : ℕ) :
    Option Search.Prefix :=
  let tv := req.time.data n
  if fine n k tv then
    let a := fastTable c req.initial.input (m-1) n
    if precise a m n k then some ⟨Enclosures.fraction n tv.mid, exportRows a m n⟩ else none
  else none

theorem tryPrefix_ok (hr : RepresentsFlight req M X V i t)
    (h : tryPrefix c req m k n = some pr) :
    pr.Good (expansion M X V i) t m k := by
  simp only [tryPrefix,fastTable_eq] at h
  split at h
  next ht =>
    split at h
    next hp =>
      cases h
      exact ⟨(export_size _ _ _).ge,(hr.time.holds n).accurate ht,
        fun _ hi => hr.initial.exported hp hi⟩
    contradiction
  contradiction

/-- At depth zero this checks a proposed bracket directly. For a positive
depth only the outer search interval needs to be supplied. -/
def tryBox (c : Circuit.Plan) (req : Enclosures.Request) (ε : ℚ) (b : Box) (depth n : ℕ) :
    Option Packet := do
  let t ← tryPrefix c req b.N b.k n
  t.trial req.weights ε (scan t.localData ε depth b)

theorem tryBox_ok (hr : RepresentsFlight req M X V i t)
    (h : tryBox c req ε b j n = some packet) :
    packet.AccurateFor M (expansion M X V i) t ∧
      packet.verify ε = some packet.output := by
  obtain ⟨u,hu,hp⟩ := Option.bind_eq_some_iff.mp h
  have he := scan_order u.localData ε j b
  apply Search.Prefix.trial_spec hr.weights _ hp
  rw [he.1,he.2]
  exact tryPrefix_ok hr hu

variable {sys : Enclosures.System} {a : Cartesian} {h : Ordinary a.x}
  {D : Set ℝ} {f : ℝ → Triple3} {y : Result}

def trial (c : Circuit.Plan) (sys : Enclosures.System) (a : Cartesian) (h : Ordinary a.x)
    (ε : ℚ) (b : Box) (depth n : ℕ) : Option Result :=
  (tryBox c (sys.request a.x a.v h a.time) (ε/2) b depth n).map (sys.finish a.x a.v a.time ε)

theorem trial_ok (H : MaximalFlight sys.physical (points a.x) (points a.v) D f)
    (he : 0 < ε) (hy : trial c sys a h ε b j n = some y) :
    y.Correct ε a.time.val D f := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
  have hs := sys.request_ok a.x a.v h a.time
  obtain ⟨ha,hv⟩ := tryBox_ok hs hp
  obtain ⟨ht,ho⟩ := hs.physical H ha hv
  exact Enclosures.System.final_error he hv ht ho

theorem trial_reaches (ha : Matches a sys.physical e z t) (H : Run sys.physical e z)
    (hall : lifetime sys.physical e z = univ) (he : 0 < ε)
    (hy : trial c sys a h ε b j n = some y) :
    Reaches sys.physical (z 0) ε y :=
  ha.reaches H (trial_ok (ha.maximal H hall) he hy)

end Reading

end ThreeBody.Space
