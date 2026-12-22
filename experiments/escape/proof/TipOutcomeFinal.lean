import TipOutcomeRegular

/-! A generic finite list on a prime family forces one of two classical symmetries. Two observed finite lists force repeated sides. -/
namespace Three.TipOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle TipCriterion ImpulseSieve
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Entry m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include c i j a l k o e r₀


theorem finite (h : (cartEquations S).IsPrime) (d : finiteRates S) :
    (pole b=0 ∧ ℓ=0 ∧ LineLaunch.AlongLine (p s,w s) ∧ ∀ t∈I,Oval.Full S (p t)) ∨
    (pole b≠0 ∧ ∃! t,IsoCartesian.pairs t (Trace.arc I p w)) := by
  rcases a.split with u|u
  · exact Or.inr ⟨u.1,CycleOutcome.obstruction c i j u l k o e r₀ (Or.inl ⟨h,d⟩)⟩
  obtain ⟨z,v,x⟩:=RayOutcome.finite c i j u l k o e r₀ h d
  exact Or.inl ⟨u.2.1,v,z,x⟩

theorem two (x y : ℝ) (u : x∈RateDate.dates I p S)
    (v : y∈RateDate.dates I p S) (d : x≠y) :
    pole b≠0 ∧ ∃! t,IsoCartesian.pairs t (Trace.arc I p w) := by
  rcases a.split with h|h
  · exact ⟨h.1,CycleOutcome.obstruction c i j h l k o e r₀ (Or.inr fun z=>d (z u v))⟩
  exact (d ((RayOutcome.observed c i j h l k o e r₀).2.2 u v)).elim

end
end Three.TipOutcome
