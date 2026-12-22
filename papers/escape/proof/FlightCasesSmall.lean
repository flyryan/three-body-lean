import FlightThinFinal

/-! An exact alternative for a velocity window, conditional on the two scalar tests. -/
namespace Three.FlightCases
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}

def tested (m : Data) := m.m₁=m.m₃ → TwinLimit.obstruction m ∧ FlightTest.obstruction m

theorem only (a : tested m) (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (u : Window b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) (f : ¬exactOn m (p s,w s) E ℓ) :
    m.m₁=m.m₃ ∧ IsoCartesian.pairs .z (Trace.arc I p w) ∧
    IsoCartesian.test m .z (p s,w s) := by
  have e : m.m₁=m.m₃ := by
    by_contra y
    exact f (OpenLaw.unequal c i j u l k y)
  obtain ⟨n,y,h⟩ : ∃ n, Geometry n (p s,w s) ∧ ¬(slice m E ℓ n ⊆ Trace.hull m (p s,w s)) := by
    by_contra g
    exact f fun n y => Classical.byContradiction fun h => g ⟨n,y,h⟩
  obtain ⟨o,v⟩:=a e
  have h₀ := FlightThin.sides e o v c i j y u l (show Thin m (p s,w s) E ℓ n from ⟨k,h⟩)
  exact ⟨e,h₀,(IsoCartesian.fixed_iff c i).mp h₀⟩

theorem complete (a : tested m) (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (u : Window b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ)
    (z : ∃ t∈I, RealPhase.dist (p t).pair .x ≠ RealPhase.dist (p t).pair .y) :
    exactOn m (p s,w s) E ℓ := by
  by_contra q
  obtain ⟨t,h,y⟩:=z
  exact y ((only a c i j u l k q).2.1 (p t,w t) (Trace.holds h))
end
end Three.FlightCases
