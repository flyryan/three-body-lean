import LineFiberFinal

/-! Describe the two possible algebraic sets using only a snapshot and the mass data. -/
namespace Three.LineComplete
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineLaunch LineOrbit
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


def permitted (m : Data) (r : Snapshot) := LineLaunch.test m r ∨ AlongLine r

def family (m : Data) (r : Snapshot) : Set Snapshot := by
  classical
  exact if LineLaunch.test m r then {b | LineKepler.Same m (ratio r.1.pair) r b}
    else chamber m (m.energy r.1 r.2) r

theorem euler (u : LineLaunch.test m r) :
    family m r={b | LineKepler.Same m (ratio r.1.pair) r b} := by
  rw [family,ite_eq_left u]

theorem varying (u : ¬LineLaunch.test m r) :
    family m r=chamber m (m.energy r.1 r.2) r := by
  rw [family,ite_eq_right u]

theorem identified (a : m.Valid r) (u : permitted m r) :
    hull m r=family m r := by
  by_cases b : LineLaunch.test m r
  · rw [euler b]
    obtain ⟨x,y,j⟩ := b
    exact LineFiber.states a ⟨x,y,same_force j x⟩
  obtain ⟨⟨J,q,w,j,l,k⟩,d⟩ := LineAll.decide_line a
  rw [varying b]
  exact ((d k j l).2.2 b (u.resolve_left b)).2.1

end
end Three.LineComplete
