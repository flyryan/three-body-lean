import LargeLaunchFinal

/-! A state in the physical chart has the prescribed centered positions. -/
namespace Three.RealFibre
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ : V ℝ} {w : Point} {r : Snapshot} {S : Set Snapshot}


def room (m : Data) (h : ℝ) (ℓ : V ℝ) (w : Point) :=
  Accept m h ℓ (edgeAt w .x) (edgeAt w .y) 0 0

theorem pair_eq (g : At m h ℓ (edgeAt w .x) (edgeAt w .y) a b r) :
    r.1.pair = w := by
  have val : observe (relative r)=atState (r.1.admissible.mpr g.shell.1.1) r.2.pair :=
    sample_eq _ _
  have x := g.rx
  have y := g.ry
  rw [val,Xcol,at_q] at x
  rw [val,Ycol,at_q] at y
  funext j
  rcases j with i|i
  · rw [← at_x r.1.pair i,← at_x w i,x]
  · rw [← at_y r.1.pair i,← at_y w i,y]

theorem place (g : At m h ℓ (edgeAt w .x) (edgeAt w .y) a b r) :
    r.1 = m.body w := by
  rw [←pair_eq g,m.centered_body g.shell.1.2.1]

theorem exists_room (m : Data) (h : ℝ) (ℓ : V ℝ) :
    ∃ w, room m h ℓ w := by
  obtain ⟨A⟩ := axes ℓ
  obtain ⟨t,u⟩ := feasible m h A
  refine ⟨pack (t • A.i) A.j,?_⟩
  rw [room,ImpulseGeometry.left,ImpulseGeometry.right]
  exact u

end
end Three.RealFibre
