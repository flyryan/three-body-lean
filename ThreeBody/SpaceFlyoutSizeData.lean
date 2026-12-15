module

public import ThreeBody.SpaceFlyoutResolution
public import ThreeBody.SpaceFlyoutHitReports

/-! # A rounded physical measurement covering many binary collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- One rounded report. Only an upper bound for the initial
diameter, a lower bound for the later diameter, and an upper bound
for elapsed time are needed in addition to the two system bounds. -/
structure SizeData (M : Masses) (Q V : Triple3) (D : Set ℝ)
    (f : ℝ → Triple3) (t : ℝ) : Prop where
  mass : M.G*M.total ≤ 13/4
  binding : weight M ≤ -M.energyOf Q V * (17/4)
  available : t ∈ D
  elapsed : 0 < t ∧ t ≤ 33
  first : diameter (f 0) ≤ 25
  last : 47 ≤ diameter (f t)

theorem SizeData.escape (i : SizeData M Q V D f t)
    (A : MaximalFlight M Q V D f) : AnyExit D f := by
  apply compare_sound rounding.1 A _ _ A.flight.origin i.available i.elapsed.1
  · simpa using i.first
  · simpa using i.last
  · simpa using i.elapsed.2
  · simpa using i.mass
  · simpa using i.binding

namespace Recurrent

/-- The same motion with recurring binary contacts supplies the
rounded data for every measurement instant between 31 and 33.
The identity of the leading body is discarded in this report. -/
lemma size_data (A : MaximalFlight system startPos startVel D f)
    (ht : t ∈ Icc 31 33) : SizeData system startPos startVel D f t := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<31) ht.1
  have H := permanent A
  refine ⟨?_,?_,H.future hp.le,⟨hp,ht.2⟩,?_,?_⟩
  · norm_num [system,Masses.total]
  · rw [energy]
    norm_num [weight,system]
  · rw [A.position]
    norm_num [diameter,startPos]
  exact le_trans (show 47 ≤ 24+3/4*t by linarith only [ht.1])
    ((H.outer t hp.le).trans (radius_le _ _))

theorem from_sizes :
    compareSizes (13/4) (17/4) 25 47 33 = true ∧
    ∃ D f, MaximalFlight system startPos startVel D f ∧
      (∀ t ∈ Icc 31 33, SizeData system startPos startVel D f t) ∧
      AnyExit D f ∧ (∀ s ≥ 0, ∃ u ∈ Ioo s (s+4), (f u).2.1 = (f u).2.2) := by
  obtain ⟨D,f,A,_,hc⟩ := recurring_release
  exact ⟨rounding.1,D,f,A,fun _ ht => size_data A ht,
    (size_data A (show (32:ℝ) ∈ Icc 31 33 by constructor <;> norm_num)).escape A,hc⟩

end Recurrent

end Ejection
end Tidal

end ThreeBody.Space
