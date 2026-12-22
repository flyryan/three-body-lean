import ImpulseBridgeProjection

/-! Unit-coupling Newtonian weights and differentiability of the relative acceleration. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

def factors (m : Data) : Edge → ℝ
  | .x => m.m₁ * m.m₂
  | .y => m.m₂ * m.m₃
  | .z => m.m₁ * m.m₃

lemma factors_pos (m : Data) (e : Edge) : 0 < factors m e := by
  cases e
  · exact mul_pos m.h₁ m.h₂
  · exact mul_pos m.h₂ m.h₃
  · exact mul_pos m.h₁ m.h₃

lemma edge_diff (x : Point) (e : Edge) (j : Fin 3) :
    DifferentiableAt ℝ (fun u => edgeAt u e j) x := by
  cases e
  · simp only [at_x]; fun_prop
  · simp only [at_y]; fun_prop
  · simp only [at_z,Pi.add_apply,at_x,at_y]; fun_prop

lemma force_component {x : Point} (e : Edge) (i : Idx) (h : edgeAt x e ≠ 0) :
    DifferentiableAt ℝ (fun u => PathForce.component u e i) x := by
  have a (j) := (edge_diff x e j).mul (edge_diff x e j)
  have n : DifferentiableAt ℝ (fun u => edgeAt u e ⋆₃ edgeAt u e) x :=
    ((a 0).add (a 1)).add (a 2)
  have r : DifferentiableAt ℝ (fun u => RealPhase.dist u e) x :=
    n.sqrt (self_ne h)
  have b : DifferentiableAt ℝ (fun u : Point => (RealPhase.dist u e)⁻¹) x :=
    r.inv ((length_pos_iff _).mpr h)
  exact (b.pow 3).mul (edge_diff x e _)

theorem force (m : Data) {v : Point} (d : edgeAt v .x ×₃ edgeAt v .y ≠ 0) :
    DifferentiableAt ℝ (PathForce.A m) v := by
  apply differentiableAt_pi.mpr
  intro i
  have a (e) := (force_component e i (velocity_edges d e)).const_mul (PathForce.coeff m e i)
  exact ((a .x).add (a .y) |>.add (a .z)).neg

def Eligible (m : Data) := Good (factors m) (PathForce.A m)

end
end Three.ImpulseBridge
