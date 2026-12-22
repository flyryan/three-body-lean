import ScaleFamilyRay

/-! At fixed placement and eligible velocity direction, only countably many feasible energies can fail. -/
namespace Three.ScaleFamily
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFinish Filter Topology
variable {m : Data} {q v : Point} {p : State} {r : Snapshot} {S : Set Snapshot}


def kinetic (m : Data) (p : State) := m.kinetic (m.body p.2)
def potential (m : Data) (p : State) := m.potential (m.body p.1)
def budget (m : Data) (p : State) (x : ℝ) := x^2*kinetic m p-potential m p
def factor (m : Data) (p : State) (h : ℝ) :=
  Real.sqrt ((h+potential m p)/kinetic m p)

theorem positive (g : ImpulseBridge.Eligible m p) :
    0 < kinetic m p ∧ 0 < potential m p := by
  have a : m.Valid (m.restore p) := placement m (FreeRank.clear g)
  have d := (m.body p.2).admissible.mp (by rw [m.body_pair]; exact FreeRank.speed_apart g)
  exact ⟨ScaleRay.kin_apart m d,Closure.pot_pos m (by
    rw [←m.body_pair p.1]
    exact (m.body p.1).admissible.mpr a.1)⟩

theorem speed_budget (m : Data) (p : State) (x : ℝ) :
    m.energy (LaunchChart.launch m 1 x p).1 (LaunchChart.launch m 1 x p).2 =
      budget m p x := by
  simp only [LaunchChart.launch,TailFlight.bodies,TailPair.stretch,one_smul,Data.energy,
    body_scale,ScaleRay.kin,budget,kinetic,potential]

theorem reaches (g : ImpulseBridge.Eligible m p) {h : ℝ} (a : -potential m p < h) :
    0 < factor m p h ∧ budget m p (factor m p h) = h := by
  have d : 0 < (h+potential m p)/kinetic m p := div_pos (by linarith) (positive g).1
  refine ⟨Real.sqrt_pos.mpr d,?_⟩
  rw [budget,factor,Real.sq_sqrt d.le,div_mul_cancel₀ _ (positive g).1.ne',add_sub_cancel_right]

theorem energies (g : ImpulseBridge.Eligible m p) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ h : ℝ, -potential m p < h → h ∉ bad →
      let r := LaunchChart.launch m 1 (factor m p h) p
      m.energy r.1 r.2 = h ∧ Single m r.1.pair r.2.pair ∧ Covers m r := by
  obtain ⟨B,n,u⟩ := ray ScaleRay.Path.speed g
  refine ⟨budget m p '' B,n.image _,?_⟩
  intro h a b
  obtain ⟨e,d⟩ := reaches g a
  have k := u _ e (fun t => b ⟨_,t,d⟩)
  have v : LaunchChart.launch m 1 (factor m p h) p =
      ScaleRay.Path.speed.launch (m.restore p) (factor m p h) :=
    launched m p ScaleRay.Path.speed _
  dsimp only
  exact ⟨(speed_budget m p _).trans d,by rw [v];exact k⟩

end
end Three.ScaleFamily
