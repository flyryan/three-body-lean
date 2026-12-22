import OpenOutcomeClass

/-! The family and exceptional-date tests on an actual ordinary motion. -/
namespace Three.OpenOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : allowed m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include c i j a l k o e r₀

theorem families (h : (cartEquations S).IsPrime) :
    ¬finiteRates S ∧ (S=m.shell E ℓ ∨
      (∃ n : V ℝ,n≠0 ∧ S=slice m E ℓ n) ∨
      (ℓ=0 ∧ SpanSpace.saturated m E ℓ S ∧ wide m S ∧
        (cartEquations S).height=(positionEquations S).height+4)) :=
  OpenFamily.families k h o e r₀ (complete c i j a l (k r₀))

theorem observed :
    (∀ t∈I,(instant (p t) (w t) ∧ ℓ≠0 ∧ {v : Triple | (p t,v)∈S}={w t}) ∨
      (¬instant (p t) (w t) ∧ Oval.Full S (p t))) ∧
    RateDate.dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} ∧
    (RateDate.dates I p S).Subsingleton :=
  OpenFamily.observed c i j a.apart l k o e r₀ (complete c i j a l (k r₀))

end
end Three.OpenOutcome
