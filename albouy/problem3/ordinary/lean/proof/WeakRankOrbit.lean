import WeakRankPhysical

/-! Every ordinary arc through the launch has all the equations of its energy and angular momentum level, and only those. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


open RealPhase.Data
variable {n : ℕ} {r : Snapshot} {s t : ℝ} {q w : ℝ → Triple} {I : Set ℝ} {c : Fin n → ℝ}

def level (m : Data) (r : Snapshot) : Set Snapshot :=
  m.shell (m.energy r.1 r.2) (m.angular r.1 r.2)

theorem Full.valid (b : Full m r) : m.Valid r := by
  obtain ⟨f,_,e,a,_⟩ := b.flight
  rw [← e]
  exact Trace.valid a _ (Trace.holds (Set.mem_univ 0))

theorem Full.member (b : Full m r) : r ∈ level m r := ⟨b.valid,rfl,rfl⟩

theorem Full.single (b : Full m r) (a : m.CartesianMotion I q w)
    (j : s ∈ I) (e : (q s,w s)=r) :
    equationsOf (Trace.arc I q w) = equationsOf (level m r) ∧
    cartEquations (Trace.arc I q w) = cartEquations (level m r) := by
  subst r
  exact EndShift.single a j b.member b.rank

theorem Full.many (b : Full m r) (a : m.CartesianMotion I q w) (j : s ∈ I)
    (e : (q s,w s)=r) (d : ∀ i, 0<c i) (o : StrictMono c) (l : t∈Sampled.times I s c)
    {P : Sampled.Poly n} (h : ∀ᶠ u in 𝓝 t, Sampled.watch q w s c u P=0) :
    Clocks.allValues (level m r) P := by
  subst r
  exact EndShift.many a j b.member b.rank d o l h

end
end Three.WeakRank
