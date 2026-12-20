import WeakRankFinal
import ImpulseSpanFinal

/-! One threshold for the product of a length and a squared speed, independent of all observation data. -/
namespace Three.LargeLaunch
noncomputable section
open RealPhase TailFlight LaunchChart ImpulseBridge FreeRank WeakRank Filter Topology
variable {m : Data} {q v : Point} {p : State} {d ν u : ℝ}


def Beyond (m : Data) (p : State) :=
  ∃ R : ℝ, 0<R ∧ ∀ d ν : ℝ, 0<d → 0<ν → R ≤ d*ν^2 →
    Conclusion m (launch m d ν p)

theorem beyond (g : Eligible m p) : Beyond m p := by
  have t : Tendsto (fun r : ℝ => m.G/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨R,h⟩ := eventually_atTop.1
    ((t.eventually (all_degrees g)).and (eventually_gt_atTop (0:ℝ)))
  refine ⟨R,(h R le_rfl).2,?_⟩
  intro d ν e b a
  exact (h _ a).1 d ν ⟨e,b,by field_simp⟩

theorem directions (h : Apart q) :
    ImpulseSieve.Abundant (fun v => ∀ m : Data, Beyond m (q,v)) := by
  obtain ⟨f,e,a,b,g⟩ := ImpulseSieve.at_positions h
  exact ⟨f,e,a,b,fun v n m => beyond (g v n m)⟩

theorem positions (h : ImpulseSieve.pole v ≠ 0)
    (e : ∀ i j, i ≠ j → ImpulseSieve.speed v i ≠ ImpulseSieve.speed v j) :
    ImpulseSieve.Abundant (fun q => ∀ m : Data, Beyond m (q,v)) := by
  obtain ⟨f,n,a,b,g⟩ := ImpulseSieve.at_velocities h e
  exact ⟨f,n,a,b,fun q w m => beyond (g q w m)⟩

end
end Three.LargeLaunch
