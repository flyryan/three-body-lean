import WeakRankConclusion

/-! Consequences for a preserved family containing the launch, with no degree or primality assumption. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


open RealPhase.Data
variable {r : Snapshot} {S : Set Snapshot}

theorem Conclusion.carries (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S) :
    cartEquations S ≤ cartEquations (level m r) := by
  obtain ⟨f,_,e,a,_⟩ := b.1
  have z := (b.2 a (Set.mem_univ 0) e).2.1
  rw [← z]
  rintro g c _ ⟨t,l,rfl⟩
  exact c _ (u a (Set.mem_univ 0) l (e.symm ▸ y))

theorem Conclusion.equations (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (s : S ⊆ level m r) : cartEquations S = cartEquations (level m r) :=
  le_antisymm (b.carries y u) (fun _ l _ x => l _ (s x))

theorem Conclusion.rigid (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (s : S ⊆ level m r) (a : m.algebraicOnEnergy (m.energy r.1 r.2) S) :
    S = level m r := by
  apply Set.Subset.antisymm s
  by_contra h
  obtain ⟨f,d,j⟩ := extra_of_closed (m:=m) ⟨s,h⟩ a
  exact j (b.carries y u d)

theorem Conclusion.height (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (s : S ⊆ level m r) :
    (cartEquations S).IsPrime ∧ (cartEquations S).height=4 := by
  rw [b.equations y u s]
  exact (m.shell_real _ _).2.2.2

theorem Conclusion.no_algebraic_rates (b : Conclusion m r) (y : r ∈ S) (u : m.Persists S)
    (s : S ⊆ level m r) : ¬algebraicRates S := by
  obtain ⟨p,t⟩ := b.height y u s
  intro a
  have d : (6:ℕ∞) ≤ (cartEquations S).height := by
    rw [(rates_iff p).mpr a]
    exact le_add_self
  rw [t] at d
  norm_num at d

end
end Three.WeakRank
