import ExitSpatialFinal

/-! A prime algebraic family with generically finite velocity choices cannot meet this motion. -/
namespace Three.ExitScaleneRates
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitSpatial MvPolynomial
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


theorem excludes (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell E ℓ) (prime : (cartEquations S).IsPrime)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r : (p s,u₁ s)∈S) : ¬finiteRates S := by
  intro f
  obtain ⟨t,z⟩:=(ExitDefect.necessary c i j a l k prime o e r f).exists
  exact no_bad m _ z

theorem least (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) :
    ¬finiteRates (Trace.hull m (p s,u₁ s)) := by
  have z := Trace.valid c _ (Trace.holds i)
  have k : (p s,u₁ s)∈m.shell (m.energy (p s) (u₁ s)) (m.angular (p s) (u₁ s)) :=
    ⟨z,rfl,rfl⟩
  have t:=Trace.arc_prime c i
  rw [(Trace.same_equations c i).1] at t
  exact excludes c i j a l (Trace.level k) t (Trace.persistent m _) (Trace.closed k) (Trace.seed z)

end
end Three.ExitScaleneRates
