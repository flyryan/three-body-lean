import WeakRankOrbit

/-! The conclusion only mentions Newtonian trajectories and tests on the physical level. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


open RealPhase.Data

def Conclusion (m : Data) (r : Snapshot) : Prop :=
  OpenFlight.Global m r ∧
  ∀ ⦃I q w⦄, m.CartesianMotion I q w → ∀ ⦃s⦄, s ∈ I → (q s,w s)=r →
    equationsOf (Trace.arc I q w) = equationsOf (level m r) ∧
    cartEquations (Trace.arc I q w) = cartEquations (level m r) ∧
    ∀ {n : ℕ} {c : Fin n → ℝ}, (∀ i, 0<c i) → StrictMono c →
      ∀ ⦃t⦄, t∈Sampled.times I s c → ∀ P : Sampled.Poly n,
        (∀ᶠ u in 𝓝 t, Sampled.watch q w s c u P=0) → Clocks.allValues (level m r) P

theorem Full.conclusion {r : Snapshot} (b : Full m r) : Conclusion m r := by
  refine ⟨b.flight,?_⟩
  intro I q w a s j e
  obtain ⟨u,v⟩ := b.single a j e
  refine ⟨u,v,?_⟩
  intro n c d o t l P h
  exact b.many a j e d o l h

theorem all_degrees (g : Eligible m p) :
    ∀ᶠ k in 𝓝 (0:ℝ), ∀ d ν, Scales m k d ν → Conclusion m (launch m d ν p) :=
  (weak g).mono fun _ a d ν e => (a d ν e).conclusion

end
end Three.WeakRank
