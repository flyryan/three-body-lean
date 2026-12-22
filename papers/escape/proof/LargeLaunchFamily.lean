import LargeLaunchRational

/-! Every member of the signed family, including the two experimental geometries, at sufficiently large scale. -/
namespace Three.LargeLaunch
noncomputable section
open RealPhase TailFlight LaunchChart ImpulseBridge FreeRank WeakRank Filter Topology
variable {m : Data} {q v : Point} {p : State} {d ν u : ℝ}


theorem seed (m : Data) : Beyond m ImpulseInteger.seed :=
  beyond (ImpulseInteger.meets m)

def band (u : ℝ) : State := (ImpulseSpan.points u,ImpulseSpan.speeds)

theorem family (m : Data) (h : 6/7 ≤ u) : Beyond m (band u) :=
  beyond (ImpulseSpan.eligible m h)

theorem missed :
    ∃ u : ℝ, u ∈ Set.Ioo (1:ℝ) 2 ∧ ¬ImpulseSieve.Pass (band u).1 (band u).2 ∧
      ∀ m : Data, Beyond m (band u) := by
  obtain ⟨u,e,t,g⟩ := ImpulseSpan.missed
  exact ⟨u,e,t,fun m => beyond (g m)⟩

theorem rational_band (a : ℚ) :
    RationalPoint (band a).1 ∧ RationalPoint (band a).2 := by
  constructor
  · refine ⟨pack ![6,0,0] ![3*a-6,4*a,0],?_⟩
    intro i
    rcases i with i|i <;> fin_cases i <;> norm_num [band,ImpulseSpan.points,pack]
  · refine ⟨pack ![1,1,0] ![-1/2,1/2,3/2],?_⟩
    intro i
    rcases i with i|i <;> fin_cases i <;> norm_num [band,ImpulseSpan.speeds,pack]

end
end Three.LargeLaunch
