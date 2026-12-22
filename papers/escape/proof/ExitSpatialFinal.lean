import ExitSpatialLevel

/-! Full shell equality for every preserved algebraic subset containing the spatial launch. -/
namespace Three.ExitSpatial
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


theorem forced (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r : (p s,u₁ s)∈S) (w : outside (p s,u₁ s)) :
    S=m.shell E ℓ ∧ ¬finiteRates S := by
  have u := Trace.smallest k e o r
  rw [hull c i j a l (k r) w] at u
  exact ⟨Set.Subset.antisymm k u,RealFibre.no_finite u⟩

theorem no_bad (m : Data) (r : State) : ¬ExitDefect.bad m r := by
  rintro ⟨v,b,g,d,H,a,_,y,_,_,n,⟨h,c⟩,z⟩
  exact z h c (ExitTiltRank.rank a y.ne' c n)

end
end Three.ExitSpatial
