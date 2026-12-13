module

public import ThreeBody.SpaceLocalInput
public import ThreeBody.SpatialWindowOutput

/-! # Physical position queries from a shared locally validated trajectory -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open ThreeBody.Release
open Enclosures hiding Point
variable {d : Input} {p : Params Cell} {i : Row Cell} {f : ℝ → Phase}
  {c : Circuit.Plan} {vs : List Choice} {ys : Path} {v : Answer}
  {X : Sphere} {T : ℝ} {ε y₂ y₃ : ℚ} {u : Target}

open Horizon.Shared (compact outputBits compact_error)
variable {sys : Enclosures.System} {X₀ V₀ : Trio} {h₀ : Ordinary X₀} {t₀ : Number}
  {D : Set ℝ} {F : ℝ → Triple3} {res : Search.Positions}

/-- The input trajectory uses no guess for the time of a collision. -/
def evolve (c : Circuit.Plan) (k : ℕ) (sys : Enclosures.System)
    (X V : Trio) (h : Ordinary X) (choices : List Choice) : Option Path :=
  build c k (sys.initial X V h).input choices

def locateAt (k : ℕ) (ys : Path) (t : Number) (ε : ℚ) (depth : ℕ) :=
  find ys.segments (requestTime k t) (ε/4) depth

def answerAt (k : ℕ) (sys : Enclosures.System) (X V : Trio) (h : Ordinary X)
    (t : Number) (ε : ℚ) (v : Answer) : Search.Positions :=
  let w := (sys.request X V h t).weights k
  let ps := v.state.positions w.1 w.2
  compact (outputBits ε) (Enclosures.restore (sys.drift X V t) (ε/2) ps)

def physical (k : ℕ) (sys : Enclosures.System) (X V : Trio) (h : Ordinary X)
    (ys : Path) (t : Number) (ε : ℚ) (depth : ℕ) : Option Search.Positions :=
  (locateAt k ys t ε depth).map (answerAt k sys X V h t ε)

/-- This theorem applies to the physical solution specified by the input.
It can be reused with different times, tolerances and depths for one path. -/
theorem center_ok (H : MaximalFlight sys.physical (points X₀) (points V₀) D F)
    (hb : evolve c k sys X₀ V₀ h₀ vs = some ys)
    (hy : locateAt k ys t₀ ε n = some v) :
    let w := (sys.request X₀ V₀ h₀ t₀).weights k
    t₀.val ∈ D ∧ ‖F t₀.val - restoreAt sys.physical (points X₀) (points V₀) t₀.val
      (Search.realize (v.state.positions w.1 w.2))‖ < ((ε/4:ℚ):ℝ) := by
  have hd := sys.request_ok X₀ V₀ h₀ t₀
  obtain ⟨z,H',hz⟩ := (hd.chart.ready sys.physical (points V₀)).run
  have h := H.unique (H'.maximal hd.chart.ordinary)
  have he := hd.initial
  rw [←hz] at he
  have hp := (from_zero H'.motion he hb).1
  obtain ⟨ht,ha⟩ := find_ok H'.motion hp (request_ok k t₀) (hd.weights k) hy
  have ht' : t₀.val ∈ D := by rwa [h.1]
  refine ⟨ht',?_⟩
  rw [h.2 ht']
  change ‖restoreAt sys.physical (points X₀) (points V₀) t₀.val _ -
    restoreAt sys.physical (points X₀) (points V₀) t₀.val _‖ < _
  rwa [restore_sub]

theorem physical_ok (H : MaximalFlight sys.physical (points X₀) (points V₀) D F)
    (hb : evolve c k sys X₀ V₀ h₀ vs = some ys) (he : 0 < ε)
    (hy : physical k sys X₀ V₀ h₀ ys t₀ ε n = some res) :
    t₀.val ∈ D ∧ ‖F t₀.val - Search.realize res‖ < (ε:ℝ) := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨ht,ho⟩ := center_ok H hb hv
  refine ⟨ht,?_⟩
  let w := (sys.request X₀ V₀ h₀ t₀).weights k
  let ps := v.state.positions w.1 w.2
  have hm := drift_error (show (0:ℚ) < ε / 2 by positivity) (sys.drift X₀ V₀ t₀) ps
  rw [Enclosures.System.drift_ok] at hm
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add ho hm)
  have hc := compact_error he (Enclosures.restore (sys.drift X₀ V₀ t₀) (ε/2) ps)
  have hr := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add ha hc)
  push_cast at hr
  exact hr.trans_le (by linarith)

end Local

end ThreeBody.Space
