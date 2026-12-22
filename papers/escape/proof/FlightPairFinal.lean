import NormalLimitFinal
import LockFinal

/-! The two obstructions on a tied triangle, for arbitrary positive masses and any spatial intercept. -/
namespace Three.FlightPair
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


theorem projected (e : m.m₁=m.m₃) : TwinLimit.obstruction m := by
  rintro v y g δ a h u d ⟨f,j,k⟩
  exact Locked.equal e a h u d j k

theorem both (m : Data) : FlightCases.tested m :=
  NormalLimit.tested projected

theorem necessary (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Window b)
    (l : Tendsto (fun t => t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) (f : ¬exactOn m (p s,w s) E ℓ) :
    m.m₁=m.m₃ ∧ IsoCartesian.pairs .z (Trace.arc I p w) ∧
    IsoCartesian.test m .z (p s,w s) :=
  FlightCases.only (both m) c i j a l k f

end
end Three.FlightPair
