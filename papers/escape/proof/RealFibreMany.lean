import RealFibrePlace

/-! At each such placement the fixed velocities range over at least a real interval under a scalar observation. -/
namespace Three.RealFibre
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ : V ℝ} {w : Point} {r : Snapshot} {S : Set Snapshot}


def read (m : Data) (w : Point) (v : Triple) : ℝ :=
  observe (relative (m.body w,v)) (az m)

def above (S : Set Snapshot) (q : Triple) := {v | (q,v) ∈ S}

theorem interval (k : room m h ℓ w) :
    read m w '' above (m.shell h ℓ) (m.body w) ∈ 𝓝 (0:ℝ) := by
  have f : ∀ᶠ t in 𝓝 (0:ℝ),
      Accept m h ℓ (edgeAt w .x) (edgeAt w .y) t 0 :=
    nearby continuousAt_const continuousAt_const continuousAt_id continuousAt_const k
  filter_upwards [f] with t g
  obtain ⟨⟨q,v⟩,a⟩ := g.lift
  have x : q = m.body w := place a
  subst q
  exact ⟨v,a.shell,a.ra⟩

theorem infinite (k : room m h ℓ w) :
    Set.Infinite (above (m.shell h ℓ) (m.body w)) :=
  (infinite_of_mem_nhds 0 (interval k)).of_image _

theorem open_room (m : Data) (h : ℝ) (ℓ : V ℝ) : IsOpen {w | room m h ℓ w} := by
  apply isOpen_iff_mem_nhds.mpr
  intro w g
  have x : ContinuousAt (fun u : Point => edgeAt u .x) w := by
    apply continuousAt_pi.mpr
    intro i
    simp only [at_x]
    exact (continuous_apply _).continuousAt
  have y : ContinuousAt (fun u : Point => edgeAt u .y) w := by
    apply continuousAt_pi.mpr
    intro i
    simp only [at_y]
    exact (continuous_apply _).continuousAt
  exact nearby x y continuousAt_const continuousAt_const g

end
end Three.RealFibre
