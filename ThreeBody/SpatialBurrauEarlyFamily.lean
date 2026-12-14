module

public import ThreeBody.SpatialBurrauEarlyAllTime

/-! # Spatial neighborhoods with and without signed propagation of the initial uncertainties -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

namespace Early

/-- The wider run keeps the signed changes in the initial data separate
from the numerical errors. Its enclosure remains an external input. -/
theorem signed_family (h : Enclosure (1/2^55) signed)
    (hp : Newton.Family.Box9 (1/2^55) Q initial)
    (hv : Newton.Family.Box9 (1/2^55) V 0) :
    ∃! f, FamilyOrbit Q V f :=
  Enclosure.all_time (Enclosure.relax h) ⟨by norm_num,hp,hv⟩

/-- The second run uses a single frame and a smaller starting box. -/
theorem plain_family (h : Enclosure (1/2^68) plain)
    (hp : Newton.Family.Box9 (1/2^68) Q initial)
    (hv : Newton.Family.Box9 (1/2^68) V 0) :
    ∃! f, FamilyOrbit Q V f :=
  Enclosure.all_time h ⟨by norm_num,hp,hv⟩

/-- The clock in the signed calculation permits an earlier start for
the stronger future bounds, uniformly for all eighteen coordinates. -/
theorem signed_early (h : Enclosure (1/2^55) signed)
    (hp : Newton.Family.Box9 (1/2^55) Q initial)
    (hv : Newton.Family.Box9 (1/2^55) V 0)
    (H : MaximalFlight masses Q V D f) (ht : 60.590004 ≤ t) :
    t ∈ D ∧ Newton.Apart (f t) (1/288) ∧ ‖pair (f t)‖ < 9/8 ∧
      47/10+21/10*(t-60.590004) < ‖away (f t)‖ := by
  have hq : Nearby (1/2^55) Q V := ⟨by norm_num,hp,hv⟩
  obtain ⟨T,hT,hc,hx,hz⟩ := h hq H
  have hw := abs_lt.mp (signed_time hT)
  have h₀ : 0 ≤ T := by linarith only [hw.1]
  have h₁ : T < 60.590004 := by linarith only [hw.2]
  obtain ⟨hm,hd⟩ := hc T (right_mem_Icc.mpr h₀)
  have hh : Snapshot (f T) (deriv f T) :=
    locate (window_larger hx (by norm_num [plain,signed]))
      (window_larger hz (by norm_num [plain,signed]))
  have hl : Launch f D T :=
    ⟨⟨_,near_energy hq,H.flight⟩,hm,
      hd.ordinary (lt_of_lt_of_le (by norm_num) gap_floor),hh.leaving⟩
  have he := hl.escape H
  have hy := h₁.le.trans ht
  exact ⟨he.domain hy,he.separation t hy,he.binary t hy,
    by linarith only [he.distance t hy,h₁]⟩

end Early

end Burrau

end ThreeBody.Space
