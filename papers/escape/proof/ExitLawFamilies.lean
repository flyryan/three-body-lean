import ExitLawCount

/-! The three possibilities for prime algebraic families meeting a scalene escape. -/
namespace Three.ExitLaw
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitSpatial
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ} {n : V ℝ}


theorem families (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell E ℓ) (prime : (cartEquations S).IsPrime)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S) (r : (p s,u₁ s)∈S) :
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S ∧
        (cartEquations S).height=(positionEquations S).height+4)) := by
  refine ⟨ExitScaleneRates.excludes c i j a l k prime o e r,?_⟩
  by_cases w : outside (p s,u₁ s)
  · exact Or.inl (ExitSpatial.forced c i j a l k o e r w).1
  unfold outside at w
  push Not at w
  obtain ⟨n,z,y⟩:=w
  obtain ⟨b,t,f,_,g⟩:=ExitFlat.result c i j a l k prime o e r z y
  by_cases h : ℓ=0
  · exact Or.inr (Or.inr ⟨h,t,f,b⟩)
  exact (g h).imp_right fun u=>Or.inl ⟨n,z,u⟩

end
end Three.ExitLaw
