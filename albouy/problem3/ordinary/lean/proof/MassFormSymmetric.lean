import MassFormForce

/-! Self-adjointness of the actual gravitational derivative, including all mass factors. -/
namespace Three.MassForm
noncomputable section
open RealPhase PathForce ImpulseBridge Filter Topology
variable {m : Data} {x y q v w : Point} {p z : State} {r t : ℝ}


def term (m : Data) (q x y : Point) (e : Edge) : ℝ :=
  let u := edgeAt q e
  let a := edgeAt x e
  let b := edgeAt y e
  factors m e * ((len u)⁻¹ ^ 3 * (a ⋆₃ b) - 3 * ((len u)⁻¹ ^ 5) * (u ⋆₃ a) * (u ⋆₃ b))

theorem term_symm (m : Data) (q x y : Point) (e : Edge) :
    term m q x y e=term m q y x e := by
  simp only [term]
  rw [dot_comm (edgeAt x e) (edgeAt y e)]
  ring

theorem derivative (m : Data) (a : Apart q) (x y : Point) :
    pair m (jac m q x) y= -(term m q x y .x + term m q x y .y + term m q x y .z) := by
  let f : ℝ → Point := fun t => q+t • x
  have r : f 0=q := by simp [f]
  have d : HasDerivAt f x 0 := ImpulseGeometry.line q x
  have n : Apart (f 0) := by rwa [r]
  have e (i : Edge) := (projection_rate (edgeAt y i) (ImpulseGeometry.edge_path d i)
    ((length_pos_iff _).mp (n i))).const_mul (factors m i)
  have h := (((e .x).add (e .y)).add (e .z)).neg
  have b := linear_rate m (vary m d n) y
  rw [r] at b
  simp only [force,contraction] at b
  rw [r] at h
  exact b.unique h

theorem symmetric (m : Data) (a : Apart q) (x y : Point) :
    pair m (jac m q x) y=pair m (jac m q y) x := by
  rw [derivative m a,derivative m a,term_symm m q x y .x,term_symm m q x y .y,
    term_symm m q x y .z]

end
end Three.MassForm
