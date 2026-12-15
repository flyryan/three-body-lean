module

public import ThreeBody.SpaceFlyoutSchedule

/-! # From computable Cartesian data to a certified escape observation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect
open Tidal.Detection (Hyperbolic eventual_iff)
variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System}

open Reading (Usable)
variable {d : Enclosures.Input} {c : Circuit.Plan} {q : ℚ} {n : ℕ}

/-- Probe at exactly one specified rational disk argument. -/
def probe (s : System) (c : Circuit.Plan) (d : Enclosures.Input) (hs : Usable d)
    (q : ℚ) (hq : |q| < 1) (n : ℕ) : Bool :=
  observe s (rowAt c d hs q hq n) n

theorem probe_sound {v : ℝ → Sphere} {I : Sphere}
    (hd : Describes d s.physical e (width s.physical e) I)
    (hv : DiskData v (coeffs s.physical e I)) {hs : Usable d} {hq : |q| < 1}
    (h : probe s c d hs q hq n = true) :
    Seen s (unpack (v q)) :=
  observe_sound (rowAt_ok hd hv c hs hq n) h

theorem probe_eventual {v : ℝ → Sphere} {I : Sphere}
    (hd : Describes d s.physical e (width s.physical e) I)
    (hv : DiskData v (coeffs s.physical e I)) (c : Circuit.Plan) (hs : Usable d)
    (hq : |q| < 1) (h : Seen s (unpack (v q))) :
    ∀ᶠ n : ℕ in atTop, probe s c d hs q hq n = true := by
  have hr := rawRow_ok (hs.consistent c hq) (Reading.computes hd hv (hs.ready c) hq)
  filter_upwards [observe_eventual hr (hv.positive _ (Reading.interior hq)) h] with n hn
  rw [probe,rowAt,single_eq]
  exact hn

variable {X Y : Trio}

/-- A predicate on a machine input, used only in proofs. -/
def DescribesInitial (s : System) (X V : Trio) (d : Enclosures.Input) : Prop :=
  ∃ z, Start s.physical (points X) (points V) z ∧
    let e := s.physical.energyOf (points X) (points V)
    Describes d s.physical e (width s.physical e) (pack (z 0) 0)

theorem describes (s : System) (X V : Trio) (h : Ordinary X) :
    DescribesInitial s X V (s.initial X V h).input := by
  obtain ⟨z,H,hz⟩ := ((charts_ok X h).ready s.physical (points V)).run
  refine ⟨z,H,?_⟩
  dsimp only
  rw [hz]
  exact s.initial_ok X V h

theorem DescribesInitial.usable (h : DescribesInitial s X Y d) : Usable d := by
  obtain ⟨z,H,hd⟩ := h
  exact Reading.usable hd H.motion.series

theorem DescribesInitial.verified (h : DescribesInitial s X Y d) (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    {hu : Usable d} {hq : |q| < 1} (ht : probe s c d hu q hq n = true) :
    Hyperbolic s.physical D f := by
  obtain ⟨z,H,hd⟩ := h
  have hg := probe_sound hd H.motion.series ht
  exact observed_escape (u := expanded (width _ _) q) H hx A hg

theorem DescribesInitial.late (h : DescribesInitial s X Y d) (hx : Ordinary X)
    (A : MaximalFlight s.physical (points X) (points Y) D f)
    (hf : Hyperbolic s.physical D f) (c : Circuit.Plan) (hu : Usable d) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      probe s c d hu (cut m) (cut_in m) n = true := by
  obtain ⟨z,H,hd⟩ := h
  filter_upwards [disk_late H hx A hf] with m hm
  exact probe_eventual hd H.motion.series c hu (cut_in m) hm

end Detect
end Enclosures

end ThreeBody.Space
