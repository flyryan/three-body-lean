import FlightCasesSmall

/-! A finite choice of velocities forces the persistent equality for this arc. -/
namespace Three.FlightCases
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}

variable (a : tested m) (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (u : Window b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include a c i j u l k o e r₀

theorem finite (h : (cartEquations S).IsPrime) (f : finiteRates S) :
    m.m₁=m.m₃ ∧ IsoCartesian.pairs .z (Trace.arc I p w) ∧
    IsoCartesian.test m .z (p s,w s) :=
  only a c i j u l (k r₀) (fun g => (OpenFamily.families k h o e r₀ g).1 f)

theorem multiple (x y : ℝ) (b₀ : x∈RateDate.dates I p S)
    (b₁ : y∈RateDate.dates I p S) (z : x≠y) :
    m.m₁=m.m₃ ∧ IsoCartesian.pairs .z (Trace.arc I p w) ∧
    IsoCartesian.test m .z (p s,w s) :=
  only a c i j u l (k r₀) (fun g => z
    ((OpenFamily.observed c i j u.apart l k o e r₀ g).2.2 b₀ b₁))
end
end Three.FlightCases
