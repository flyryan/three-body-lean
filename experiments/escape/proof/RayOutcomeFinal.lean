import RayOutcomeFamily

/-! Finite velocity choices at the observed positions can occur at most once, for any ordering and with no assumption of primality. -/
namespace Three.RayOutcome
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid RayCycle 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : RayCycle.target m b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : S ⊆ m.shell E ℓ) (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r₀ : (p s,w s)∈S)
include c i j a l k o e r₀

theorem observed :
    (∀ t∈I,(instant (p t) (w t) ∧ ℓ≠0 ∧ {v : Triple | (p t,v)∈S}={w t}) ∨
      (¬instant (p t) (w t) ∧ Oval.Full S (p t))) ∧
    RateDate.dates I p S={t : ℝ | t∈I ∧ instant (p t) (w t)} ∧
    (RateDate.dates I p S).Subsingleton := by
  by_cases f : LineLaunch.AlongLine (p s,w s)
  · have u:=RateFamilies.contains c i o r₀
    have t:=RayOval.all c i j a l f e u
    have d : RateDate.dates I p S=∅ := Set.eq_empty_of_forall_notMem
      (fun _ h=>(t _ h.1).infinite h.2)
    have z (r) (v : r∈I) : ¬instant (p r) (w r) := by
      intro x
      apply (t r v).infinite
      rw [RateRigid.singleton x k (u (Trace.holds v))]
      exact Set.finite_singleton _
    refine ⟨fun _ h=>Or.inr ⟨z _ h,t _ h⟩,d.trans ?_,by rw [d];exact Set.subsingleton_empty⟩
    symm
    apply Set.eq_empty_of_forall_notMem
    intro r h
    exact z r h.1 h.2
  exact OpenFamily.observed c i j a.1 l k o e r₀ (RayLabels.complete c i j a l (k r₀) f)

end
end Three.RayOutcome
